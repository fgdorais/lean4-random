/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.DiscardBlock.Ranlux
public import Random.Engine.MersenneTwister.MT19937
public import Random.Engine.ShuffleOrder.KnuthB

public section

/-! # Seed sequences of C++

`Random.SeedSeq` is `std::seed_seq` from C++: `generate n` gives the `n` words of
`seq.generate(first, first + n)`, by the algorithm that the C++ standard specifies
([rand.util.seedseq]), so it is the same in every standard library. The engines seeded by a
`std::seed_seq`, as `std::mt19937 gen(seq)`, have `ofSeedSeq`, after [rand.eng]: `MT19937`,
`MT19937_64`, `MinStdRand0`, `MinStdRand`, `Ranlux24Base`, `Ranlux48Base`, `Ranlux24`, `Ranlux48`
and `KnuthB`.

Sample usage:
```
import Random.Seed.SeedSeq

open Random

#eval (SeedSeq.mk #[1, 2, 3]).generate 2 -- #[2039731893, 260350100]
```
-/

namespace Random

/-- `std::seed_seq`: the seed values, as 32-bit words. -/
structure SeedSeq where
  /-- The seed values, reduced modulo `2 ^ 32`. -/
  values : Array UInt32

namespace SeedSeq

/-- `generate(first, first + n)`: `n` words mixing the seed values, as [rand.util.seedseq]. -/
def generate (q : SeedSeq) (n : Nat) : Array UInt32 := Id.run do
  if n = 0 then return #[]
  let s := q.values.size
  let t := if n ≥ 623 then 11 else if n ≥ 68 then 7 else if n ≥ 39 then 5 else if n ≥ 7 then 3
    else (n - 1) / 2
  let p := (n - t) / 2
  let q' := p + t
  let m := max (s + 1) n
  let T (x : UInt32) : UInt32 := x ^^^ x >>> 27
  let mut b : Array UInt32 := Array.replicate n 0x8b8b8b8b
  for k in [0:m] do
    let r1 := 1664525 * T (b[k % n]! ^^^ b[(k + p) % n]! ^^^ b[(k + n - 1) % n]!)
    let r2 := r1 + (if k = 0 then s.toUInt32 else if k ≤ s then (k % n).toUInt32 + q.values[k - 1]!
      else (k % n).toUInt32)
    b := b.modify ((k + p) % n) (· + r1)
    b := b.modify ((k + q') % n) (· + r2)
    b := b.set! (k % n) r2
  for k in [m:m + n] do
    let r3 := 1566083941 * T (b[k % n]! + b[(k + p) % n]! + b[(k + n - 1) % n]!)
    let r4 := r3 - (k % n).toUInt32
    b := b.modify ((k + p) % n) (· ^^^ r3)
    b := b.modify ((k + q') % n) (· ^^^ r4)
    b := b.set! (k % n) r4
  return b

end SeedSeq

/-- `std::mt19937(seq)` and `seed(seq)`: the 624 words of `seq.generate 624`, with the first word
set to `2 ^ 31` if all the bits of the state are zero, except the 31 low bits of the first word,
which the twist ignores. -/
def _root_.Random.MersenneTwister.MT19937.ofSeedSeq (q : SeedSeq) : MersenneTwister.MT19937 :=
  let a := q.generate 624
  let a := if a[0]! &&& 0x80000000 = 0 && (a.extract 1).all (· = 0) then a.set! 0 0x80000000
    else a
  .ofVector (.ofFn fun i => a[i]!) 0

/-- `std::mt19937_64(seq)` and `seed(seq)`: the 312 words made of the 624 words of
`seq.generate 624`, low word first, with the first word set to `2 ^ 63` if all the bits of the
state are zero, except the 31 low bits of the first word, which the twist ignores. -/
def _root_.Random.MersenneTwister.MT19937_64.ofSeedSeq (q : SeedSeq) :
    MersenneTwister.MT19937_64 :=
  let a := q.generate 624
  let w : Array UInt64 := (Array.range 312).map fun i =>
    a[2 * i]!.toUInt64 ||| a[2 * i + 1]!.toUInt64 <<< 32
  let w := if w[0]! &&& 0xFFFFFFFF80000000 = 0 && (w.extract 1).all (· = 0) then
    w.set! 0 0x8000000000000000 else w
  .ofVector (.ofFn fun i => w[i]!) 0

/-- `std::minstd_rand0(seq)`, `std::minstd_rand(seq)` and `seed(seq)`: the fourth word of
`seq.generate 4` modulo `2 ^ 31 - 1`, or `1` if that is `0`. -/
def _root_.Random.LinearCongruential.MinStd.ofSeedSeq (q : SeedSeq) :
    LinearCongruential.MinStd a :=
  LinearCongruential.MinStd.init ((q.generate 4)[3]! % 2147483647)

/-- `std::ranlux24_base(seq)` and `seed(seq)`: the 24 words of `seq.generate 24` modulo `2 ^ 24`,
with the carry set if the last one is zero. -/
def _root_.Random.SubtractWithCarry.Ranlux24Base.ofSeedSeq (q : SeedSeq) :
    SubtractWithCarry.Ranlux24Base :=
  let a := (q.generate 24).map (· &&& 0xffffff)
  .ofVector (.ofFn fun i => a[i]!) (a[23]! = 0) 0

/-- `std::ranlux48_base(seq)` and `seed(seq)`: the 12 words made of the 24 words of
`seq.generate 24`, low word first, modulo `2 ^ 48`, with the carry set if the last one is zero. -/
def _root_.Random.SubtractWithCarry.Ranlux48Base.ofSeedSeq (q : SeedSeq) :
    SubtractWithCarry.Ranlux48Base :=
  let a := q.generate 24
  let w : Array UInt64 := (Array.range 12).map fun i =>
    (a[2 * i]!.toUInt64 ||| a[2 * i + 1]!.toUInt64 <<< 32) &&& 0xffffffffffff
  .ofVector (.ofFn fun i => w[i]!) (w[11]! = 0) 0

/-- `std::ranlux24(seq)` and `seed(seq)`: the base engine seeded with `seq`. -/
def _root_.Random.DiscardBlock.Ranlux24.ofSeedSeq (q : SeedSeq) : DiscardBlock.Ranlux24 :=
  DiscardBlock.ranlux24.ofEngine (SubtractWithCarry.Ranlux24Base.ofSeedSeq q)

/-- `std::ranlux48(seq)` and `seed(seq)`: the base engine seeded with `seq`. -/
def _root_.Random.DiscardBlock.Ranlux48.ofSeedSeq (q : SeedSeq) : DiscardBlock.Ranlux48 :=
  DiscardBlock.ranlux48.ofEngine (SubtractWithCarry.Ranlux48Base.ofSeedSeq q)

/-- `std::knuth_b(seq)` and `seed(seq)`: the base engine seeded with `seq`, then the table filled
from it. -/
def _root_.Random.ShuffleOrder.KnuthB.ofSeedSeq (q : SeedSeq) : ShuffleOrder.KnuthB :=
  ShuffleOrder.knuth_b.ofEngine (LinearCongruential.MinStd.ofSeedSeq q)

end Random
