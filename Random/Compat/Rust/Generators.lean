/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Compat.Rust.Rng
public import Random.Engine.ChaCha
public import Random.Engine.PCG.Fast
public import Random.Engine.Xoshiro.PlusPlus
public import Random.Seed.SplitMix

public section

/-! # Rust's generators

The generators of Rust's `rand`, `rand_chacha`, `chacha20` and `rand_pcg` crates, on the engines of
`Random.Engine`, with Rust's seeding and its ways of making 32-bit and 64-bit words:

- `ChaChaRng rounds`, the ChaCha generators `ChaCha8Rng`, `ChaCha12Rng` and `ChaCha20Rng`, on
  `ChaCha rounds`, and `StdRng`, which is `ChaCha12Rng`. Their 64-bit words are two 32-bit words,
  low word first.
- `Xoshiro256PlusPlus` on `Xoshiro.Xoshiro256PP`, which is `SmallRng` on 64-bit platforms, and
  `Xoshiro128PlusPlus` on `Xoshiro.Xoshiro128PP`. They are seeded from 64-bit numbers with
  SplitMix64, and their 32-bit word is the high half of a 64-bit word.
- `Pcg32`, `Pcg64`, `Pcg64Mcg` and `Pcg64Dxsm` on `PCG.PCG32`, `PCG.PCG64` (with increment `0` for
  `Pcg64Mcg`) and `PCG.PCG64DXSM`. Their 32-bit word is the low half of a 64-bit word.

From the same seed, `nextU32`, `nextU64` and `fillBytes` give the same values as Rust. Other
generators are seeded from 64-bit numbers with the PCG32 outputs of `Rng.seedFromU64`.

This follows `rand` 0.10, `rand_chacha` 0.10, `chacha20` 0.10 and `rand_pcg` 0.10.

Sample usage:
```
import Random.Compat.Rust.Generators

open Random.Rust

#eval (StdRng.seedFromU64 42).nextU32.1 -- 572990626
#eval (Rng.nextU64 (SmallRng.seedFromU64 0)).1 -- 5987356902031041503
#eval (Rng.nextU32 (Pcg32.new 42 54)).1 -- 2707161783
```
-/

namespace Random.Rust

/-! ### ChaCha -/

/-- Rust's ChaCha generators with `rounds` rounds. -/
abbrev ChaChaRng (rounds : Nat) := ChaCha rounds

/-- `rand::rngs::StdRng`, which is `ChaCha12Rng`. -/
abbrev StdRng := ChaChaRng 12

instance : Rng (ChaCha rounds) where
  nextU32 := ChaCha.next
  nextU64 := Rng.next64Via32 ChaCha.next
  fillBytes := Rng.fillBytesVia32 ChaCha.next

namespace ChaChaRng

/-- `from_seed(seed)`: the key of the eight little endian words of the 32 bytes of `seed`, on stream
`0`. -/
def fromSeed (rounds : Nat) (seed : ByteArray) : ChaChaRng rounds :=
  .ofKey (.ofFn fun i => Rng.readU32 seed (4 * i))

/-- `seed_from_u64(n)`: `fromSeed` of `Rng.seedFromU64 n 32`. -/
def seedFromU64 (rounds : Nat) (n : UInt64) : ChaChaRng rounds :=
  fromSeed rounds (Rng.seedFromU64 n 32)

/-- `next_u32`. -/
@[inline] def nextU32 (s : ChaChaRng rounds) : UInt32 × ChaChaRng rounds := Rng.nextU32 s

/-- `get_word_pos()`: the position of the next word in the key stream. -/
def wordPos (s : ChaChaRng rounds) : Nat := ChaCha.wordPos s

/-- `set_word_pos(pos)`: move to the position `pos` in the key stream. -/
def setWordPos (s : ChaChaRng rounds) (pos : Nat) : ChaChaRng rounds := ChaCha.setWordPos s pos

/-- `set_stream(stream)`: switch to the stream `stream`. As in `rand_chacha`, this keeps the
position in the key stream; with `keepPos := false`, this moves to the start of the stream, as in
the `chacha20` crate. -/
def setStream (s : ChaChaRng rounds) (stream : UInt64) (keepPos : Bool := true) :
    ChaChaRng rounds :=
  if keepPos then (ChaCha.setStream s stream).setWordPos (ChaCha.wordPos s)
  else ChaCha.setStream s stream

end ChaChaRng

namespace StdRng

/-- `StdRng::from_seed(seed)`: `ChaCha12Rng::from_seed(seed)`. -/
def fromSeed (seed : ByteArray) : StdRng := ChaChaRng.fromSeed 12 seed

/-- `StdRng::seed_from_u64(n)`: `ChaCha12Rng::seed_from_u64(n)`. -/
def seedFromU64 (n : UInt64) : StdRng := ChaChaRng.seedFromU64 12 n

end StdRng

/-! ### Xoshiro -/

/-- Rust's `Xoshiro256PlusPlus`. -/
abbrev Xoshiro256PlusPlus := Xoshiro.Xoshiro256PP

/-- `rand::rngs::SmallRng` on 64-bit platforms, which is `Xoshiro256PlusPlus`. -/
abbrev SmallRng := Xoshiro256PlusPlus

instance : Rng Xoshiro.Xoshiro256PP where
  nextU32 s := let (x, s) := s.next; ((x >>> 32).toUInt32, s)
  nextU64 := Xoshiro.Xoshiro256PP.next
  fillBytes := Rng.fillBytesVia64 Xoshiro.Xoshiro256PP.next

namespace Xoshiro256PlusPlus

/-- `seed_from_u64(n)`: four outputs of SplitMix64 from `n`. -/
def seedFromU64 (n : UInt64) : Xoshiro256PlusPlus := Xoshiro.Xoshiro256PP.ofSplitMix n

/-- `from_seed(seed)`: the four little endian words of the 32 bytes of `seed`, or `seedFromU64 0`
if they are all zero. -/
def fromSeed (seed : ByteArray) : Xoshiro256PlusPlus :=
  let s : Xoshiro256PlusPlus :=
    ⟨Rng.readU64 seed 0, Rng.readU64 seed 8, Rng.readU64 seed 16, Rng.readU64 seed 24⟩
  if s.s0 = 0 && s.s1 = 0 && s.s2 = 0 && s.s3 = 0 then seedFromU64 0 else s

end Xoshiro256PlusPlus

namespace SmallRng

/-- `SmallRng::seed_from_u64(n)`: `Xoshiro256PlusPlus::seed_from_u64(n)`. -/
def seedFromU64 (n : UInt64) : SmallRng := Xoshiro256PlusPlus.seedFromU64 n

/-- `SmallRng::from_seed(seed)`: `Xoshiro256PlusPlus::from_seed(seed)`. -/
def fromSeed (seed : ByteArray) : SmallRng := Xoshiro256PlusPlus.fromSeed seed

end SmallRng

/-- Rust's `Xoshiro128PlusPlus`. -/
abbrev Xoshiro128PlusPlus := Xoshiro.Xoshiro128PP

instance : Rng Xoshiro.Xoshiro128PP where
  nextU32 := Xoshiro.Xoshiro128PP.next
  nextU64 := Rng.next64Via32 Xoshiro.Xoshiro128PP.next
  fillBytes := Rng.fillBytesVia32 Xoshiro.Xoshiro128PP.next

namespace Xoshiro128PlusPlus

/-- `seed_from_u64(n)`: two outputs of SplitMix64 from `n`, low halves first. -/
def seedFromU64 (n : UInt64) : Xoshiro128PlusPlus := Xoshiro.Xoshiro128PP.ofSplitMix n

/-- `from_seed(seed)`: the four little endian words of the 16 bytes of `seed`, or `seedFromU64 0`
if they are all zero. -/
def fromSeed (seed : ByteArray) : Xoshiro128PlusPlus :=
  let s : Xoshiro128PlusPlus :=
    ⟨Rng.readU32 seed 0, Rng.readU32 seed 4, Rng.readU32 seed 8, Rng.readU32 seed 12⟩
  if s.s0 = 0 && s.s1 = 0 && s.s2 = 0 && s.s3 = 0 then seedFromU64 0 else s

end Xoshiro128PlusPlus

/-! ### PCG -/

/-- Rust's `Pcg32`, `Lcg64Xsh32`. -/
abbrev Pcg32 := PCG.PCG32

instance : Rng PCG.PCG32 where
  nextU32 := PCG.PCG32.next
  nextU64 := Rng.next64Via32 PCG.PCG32.next
  fillBytes := Rng.fillBytesVia32 PCG.PCG32.next

namespace Pcg32

/-- `from_state_incr(state, increment)`: add the increment to the state, then step. -/
def fromStateIncr (state increment : UInt64) : Pcg32 :=
  PCG.PCG32.step ⟨state + increment, increment⟩

/-- `new(state, stream)`. -/
def new (state stream : UInt64) : Pcg32 := fromStateIncr state (stream <<< 1 ||| 1)

/-- `from_seed(seed)`: the state and increment from the two little endian words of `seed`. -/
def fromSeed (seed : ByteArray) : Pcg32 :=
  fromStateIncr (Rng.readU64 seed 0) (Rng.readU64 seed 8 ||| 1)

/-- `seed_from_u64(n)`. -/
def seedFromU64 (n : UInt64) : Pcg32 := fromSeed (Rng.seedFromU64 n 16)

/-- `advance(delta)`: as `delta` steps. -/
def advance (s : Pcg32) (delta : UInt64) : Pcg32 := PCG.PCG32.advance s delta.toNat

end Pcg32

/-- The 128-bit word of two little endian 64-bit words at the byte `i` of `b`. -/
private def readU128 (b : ByteArray) (i : Nat) : PCG.U128 :=
  ⟨Rng.readU64 b (i + 8), Rng.readU64 b i⟩

/-- Rust's `Pcg64`, `Lcg128Xsl64`, and `Pcg64Mcg`, `Mcg128Xsl64`, which has increment `0`. -/
abbrev Pcg64 := PCG.PCG64

instance : Rng PCG.PCG64 where
  nextU32 s := let (x, s) := s.next; (x.toUInt32, s)
  nextU64 := PCG.PCG64.next
  fillBytes := Rng.fillBytesVia64 PCG.PCG64.next

namespace Pcg64

/-- `from_state_incr(state, increment)`: add the increment to the state, then step. -/
def fromStateIncr (state increment : PCG.U128) : Pcg64 :=
  PCG.PCG64.step ⟨state.add increment, increment⟩

/-- `new(state, stream)`. -/
def new (state stream : Nat) : Pcg64 := fromStateIncr (.ofNat state) (.ofNat (2 * stream + 1))

/-- `from_seed(seed)`: the state and increment from the four little endian words of `seed`. -/
def fromSeed (seed : ByteArray) : Pcg64 :=
  let i := readU128 seed 16
  fromStateIncr (readU128 seed 0) ⟨i.hi, i.lo ||| 1⟩

/-- `seed_from_u64(n)`. -/
def seedFromU64 (n : UInt64) : Pcg64 := fromSeed (Rng.seedFromU64 n 32)

/-- `advance(delta)`: as `delta` steps. -/
def advance (s : Pcg64) (delta : Nat) : Pcg64 := PCG.PCG64.advance s delta

end Pcg64

/-- Rust's `Pcg64Mcg`, `Mcg128Xsl64`: `PCG.PCG64` with increment `0`. -/
abbrev Pcg64Mcg := PCG.PCG64

namespace Pcg64Mcg

/-- `new(state)`: the state made odd. -/
def new (state : Nat) : Pcg64Mcg := PCG.PCG64.seedMCG (.ofNat state)

/-- `from_seed(seed)`: the state from the two little endian words of `seed`. -/
def fromSeed (seed : ByteArray) : Pcg64Mcg := PCG.PCG64.seedMCG (readU128 seed 0)

/-- `seed_from_u64(n)`. -/
def seedFromU64 (n : UInt64) : Pcg64Mcg := fromSeed (Rng.seedFromU64 n 16)

/-- `advance(delta)`: as `delta` steps. -/
def advance (s : Pcg64Mcg) (delta : Nat) : Pcg64Mcg := PCG.PCG64.advance s delta

end Pcg64Mcg

/-- Rust's `Pcg64Dxsm`, `Lcg128CmDxsm64`. -/
abbrev Pcg64Dxsm := PCG.PCG64DXSM

instance : Rng PCG.PCG64DXSM where
  nextU32 s := let (x, s) := s.next; (x.toUInt32, s)
  nextU64 := PCG.PCG64DXSM.next
  fillBytes := Rng.fillBytesVia64 PCG.PCG64DXSM.next

namespace Pcg64Dxsm

/-- `from_state_incr(state, increment)`: add the increment to the state, then step. -/
def fromStateIncr (state increment : PCG.U128) : Pcg64Dxsm :=
  PCG.PCG64DXSM.step ⟨state.add increment, increment⟩

/-- `new(state, stream)`. -/
def new (state stream : Nat) : Pcg64Dxsm := fromStateIncr (.ofNat state) (.ofNat (2 * stream + 1))

/-- `from_seed(seed)`: the state and increment from the four little endian words of `seed`. -/
def fromSeed (seed : ByteArray) : Pcg64Dxsm :=
  let i := readU128 seed 16
  fromStateIncr (readU128 seed 0) ⟨i.hi, i.lo ||| 1⟩

/-- `seed_from_u64(n)`. -/
def seedFromU64 (n : UInt64) : Pcg64Dxsm := fromSeed (Rng.seedFromU64 n 32)

/-- `advance(delta)`: as `delta` steps. -/
def advance (s : Pcg64Dxsm) (delta : Nat) : Pcg64Dxsm := PCG.PCG64DXSM.advance s delta

end Pcg64Dxsm

end Random.Rust
