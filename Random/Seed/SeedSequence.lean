/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public section

/-! # Seed sequences with an entropy pool

`Random.SeedSequence` turns seeds of any size into the initial states of generators, by Kern's
design for NumPy, after O'Neill's `seed_seq_fe`: the entropy is hashed into a pool of 32-bit words
(4 by default), from which `generateState` makes as many words as a generator needs, and `spawn`
makes independent child sequences, as for parallel streams. This is `numpy.random.SeedSequence`,
from which `numpy.random.default_rng(seed)` and NumPy's bit generators all start.

This follows `numpy/random/bit_generator.pyx` of NumPy 2.

### References:

- O'Neill, Melissa E. (2015), [**Developing a seed_seq alternative**](
  https://www.pcg-random.org/posts/developing-a-seed_seq-alternative.html).

Sample usage:
```
import Random.Seed.SeedSequence

open Random

#eval (SeedSequence.ofNat 42).generateState 2 -- #[3444837047, 2669555309]
```
-/

namespace Random

/-- A seed sequence, as NumPy's `SeedSequence`: the entropy and spawn key as 32-bit words, and the
entropy pool. -/
structure SeedSequence where
  /-- The entropy, as 32-bit words. -/
  entropy : Array UInt32
  /-- The spawn key, as 32-bit words. -/
  spawnKey : Array UInt32 := #[]
  /-- The size of the pool, at least `4`. -/
  poolSize : Nat := 4
  /-- The number of children spawned so far. -/
  childrenSpawned : Nat := 0
  /-- The entropy pool. -/
  pool : Array UInt32
  deriving Inhabited

namespace SeedSequence

/-- The 32-bit words of `n`, least significant first; `#[0]` for `0`. As `_int_to_uint32_array`. -/
def words (n : Nat) (w : Array UInt32 := #[]) : Array UInt32 :=
  let w := w.push n.toUInt32
  if h : n < 2 ^ 32 then w else words (n / 2 ^ 32) w
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide) (Nat.le_of_not_lt h)) (by decide)

/-- `hashmix`: hash a value with the multiplier `h`, which is updated. -/
@[inline] private def hashmix (v h : UInt32) : UInt32 × UInt32 :=
  let v := v ^^^ h
  let h := h * 0x931e8875
  let v := v * h
  (v ^^^ v >>> 16, h)

/-- `mix`: combine two words. -/
@[inline] private def mix (x y : UInt32) : UInt32 :=
  let r := 0xca01f9dd * x - 0x4973f715 * y
  r ^^^ r >>> 16

/-- `mix_entropy`: hash the entropy words into a pool of `n` words. -/
def mixEntropy (n : Nat) (entropy : Array UInt32) : Array UInt32 := Id.run do
  let mut h : UInt32 := 0x43b0d7e5
  let mut pool : Array UInt32 := .emptyWithCapacity n
  for i in [0:n] do
    let (v, h') := hashmix (entropy[i]?.getD 0) h
    h := h'
    pool := pool.push v
  for src in [0:n] do
    for dst in [0:n] do
      if src != dst then
        let (v, h') := hashmix pool[src]! h
        h := h'
        pool := pool.set! dst (mix pool[dst]! v)
  for src in [n:entropy.size] do
    for dst in [0:n] do
      let (v, h') := hashmix entropy[src]! h
      h := h'
      pool := pool.set! dst (mix pool[dst]! v)
  return pool

/-- `SeedSequence(entropy, spawn_key=spawnKey, pool_size=poolSize)` for entropy and spawn key given
as 32-bit words. When the spawn key is not empty, the entropy is padded with zeros to the pool size,
as NumPy does since 1.19. -/
def ofWords (entropy : Array UInt32) (spawnKey : Array UInt32 := #[]) (poolSize : Nat := 4) :
    SeedSequence :=
  let run := if !spawnKey.isEmpty && entropy.size < poolSize then
    entropy ++ .replicate (poolSize - entropy.size) 0 else entropy
  { entropy, spawnKey, poolSize, pool := mixEntropy poolSize (run ++ spawnKey) }

/-- `SeedSequence(n)` for a natural number `n`. -/
def ofNat (n : Nat) (spawnKey : List Nat := []) (poolSize : Nat := 4) : SeedSequence :=
  ofWords (words n) (spawnKey.foldl (fun w k => w ++ words k) #[]) poolSize

/-- `SeedSequence([n₀, n₁, …])` for a list of natural numbers, whose words are concatenated. -/
def ofList (l : List Nat) (spawnKey : List Nat := []) (poolSize : Nat := 4) : SeedSequence :=
  ofWords (l.foldl (fun w n => w ++ words n) #[]) (spawnKey.foldl (fun w k => w ++ words k) #[])
    poolSize

/-- `generate_state(n, np.uint32)`: `n` words made from the pool, cycling over it. -/
def generateState (s : SeedSequence) (n : Nat) : Array UInt32 := Id.run do
  let mut h : UInt32 := 0x8b51f9dd
  let mut out : Array UInt32 := .emptyWithCapacity n
  for i in [0:n] do
    let v := s.pool[i % s.pool.size]! ^^^ h
    h := h * 0x58f38ded
    let v := v * h
    out := out.push (v ^^^ v >>> 16)
  return out

/-- `generate_state(n, np.uint64)`: `n` words of 64 bits, each made of two 32-bit words of
`generateState`, the first one low. -/
def generateState64 (s : SeedSequence) (n : Nat) : Array UInt64 :=
  let w := s.generateState (2 * n)
  (Array.range n).map fun i => w[2 * i]!.toUInt64 ||| w[2 * i + 1]!.toUInt64 <<< 32

/-- `spawn(n)`: `n` children, whose spawn keys extend this one with the next `n` child numbers. -/
def spawn (s : SeedSequence) (n : Nat) : Array SeedSequence × SeedSequence :=
  let start := s.childrenSpawned
  ((Array.range n).map fun i =>
      ofWords s.entropy (s.spawnKey.push (start + i).toUInt32) s.poolSize,
    { s with childrenSpawned := start + n })

end SeedSequence

end Random
