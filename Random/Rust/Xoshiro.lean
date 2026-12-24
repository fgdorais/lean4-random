/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Rust.Rng

public section

/-! # Rust's Xoshiro generators and `SmallRng`

`Random.Rust.Xoshiro256PlusPlus` and `Random.Rust.Xoshiro128PlusPlus` reproduce the generators of
the same names in Rust's `rand` crate, after Blackman and Vigna, and `SmallRng` is
`rand::rngs::SmallRng` on 64-bit platforms, which is `Xoshiro256PlusPlus`: from the same seed,
`nextU32`, `nextU64` and `fillBytes` give the same values as Rust. On 32-bit platforms, `SmallRng`
is `Xoshiro128PlusPlus` instead.

Their `seedFromU64` fills the state with SplitMix64, not with the PCG32 of other generators, and an
all-zero seed is replaced by `seedFromU64 0`. `Xoshiro256PlusPlus` gives the high half of a 64-bit
word as its 32-bit word, and `Xoshiro128PlusPlus` gives two 32-bit words, low word first, as its
64-bit word.

This follows `rand` 0.10.

Sample usage:
```
import Random.Rust.Xoshiro

open Random.Rust

#eval (SmallRng.seedFromU64 0).nextU64.1 -- 5987356902031041503
```
-/

namespace Random.Rust

/-- One step of SplitMix64, as in `seed_from_u64` of the Xoshiro generators. -/
@[inline] def splitMix64 (state : UInt64) : UInt64 × UInt64 :=
  let state := state + 0x9e3779b97f4a7c15
  let z := state
  let z := (z ^^^ z >>> 30) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ z >>> 27) * 0x94d049bb133111eb
  (z ^^^ z >>> 31, state)

/-- The Xoshiro256++ generator of Blackman and Vigna. -/
structure Xoshiro256PlusPlus where
  /-- The state, not all zero. -/
  s0 : UInt64
  /-- The state, not all zero. -/
  s1 : UInt64
  /-- The state, not all zero. -/
  s2 : UInt64
  /-- The state, not all zero. -/
  s3 : UInt64
  deriving Inhabited, BEq, Repr

/-- `rand::rngs::SmallRng` on 64-bit platforms, which is `Xoshiro256PlusPlus`. -/
abbrev SmallRng := Xoshiro256PlusPlus

namespace Xoshiro256PlusPlus

/-- `seed_from_u64(n)`: four outputs of SplitMix64 from `n`. -/
def seedFromU64 (n : UInt64) : Xoshiro256PlusPlus :=
  let (a, n) := splitMix64 n
  let (b, n) := splitMix64 n
  let (c, n) := splitMix64 n
  let (d, _) := splitMix64 n
  ⟨a, b, c, d⟩

/-- `from_seed(seed)`: the four little endian words of the 32 bytes of `seed`, or `seedFromU64 0`
if they are all zero. -/
def fromSeed (seed : ByteArray) : Xoshiro256PlusPlus :=
  let s : Xoshiro256PlusPlus :=
    ⟨Rng.readU64 seed 0, Rng.readU64 seed 8, Rng.readU64 seed 16, Rng.readU64 seed 24⟩
  if s.s0 = 0 && s.s1 = 0 && s.s2 = 0 && s.s3 = 0 then seedFromU64 0 else s

/-- `next_u64`. -/
@[inline] def nextU64 (s : Xoshiro256PlusPlus) : UInt64 × Xoshiro256PlusPlus :=
  let rotl (x : UInt64) (k : UInt64) : UInt64 := x <<< k ||| x >>> (64 - k)
  let res := rotl (s.s0 + s.s3) 23 + s.s0
  let t := s.s1 <<< 17
  let s2 := s.s2 ^^^ s.s0
  let s3 := s.s3 ^^^ s.s1
  let s1 := s.s1 ^^^ s2
  let s0 := s.s0 ^^^ s3
  (res, ⟨s0, s1, s2 ^^^ t, rotl s3 45⟩)

/-- `next_u32`: the high half of `next_u64`. -/
@[inline] def nextU32 (s : Xoshiro256PlusPlus) : UInt32 × Xoshiro256PlusPlus :=
  let (x, s) := s.nextU64
  ((x >>> 32).toUInt32, s)

instance : Rng Xoshiro256PlusPlus where
  nextU32 := nextU32
  nextU64 := nextU64
  fillBytes := Rng.fillBytesVia64 nextU64

end Xoshiro256PlusPlus

namespace SmallRng

/-- `SmallRng::seed_from_u64(n)`: `Xoshiro256PlusPlus::seed_from_u64(n)`. -/
def seedFromU64 (n : UInt64) : SmallRng := Xoshiro256PlusPlus.seedFromU64 n

/-- `SmallRng::from_seed(seed)`: `Xoshiro256PlusPlus::from_seed(seed)`. -/
def fromSeed (seed : ByteArray) : SmallRng := Xoshiro256PlusPlus.fromSeed seed

end SmallRng

/-- The Xoshiro128++ generator of Blackman and Vigna. -/
structure Xoshiro128PlusPlus where
  /-- The state, not all zero. -/
  s0 : UInt32
  /-- The state, not all zero. -/
  s1 : UInt32
  /-- The state, not all zero. -/
  s2 : UInt32
  /-- The state, not all zero. -/
  s3 : UInt32
  deriving Inhabited, BEq, Repr

namespace Xoshiro128PlusPlus

/-- `seed_from_u64(n)`: two outputs of SplitMix64 from `n`, low halves first. -/
def seedFromU64 (n : UInt64) : Xoshiro128PlusPlus :=
  let (a, n) := splitMix64 n
  let (b, _) := splitMix64 n
  ⟨a.toUInt32, (a >>> 32).toUInt32, b.toUInt32, (b >>> 32).toUInt32⟩

/-- `from_seed(seed)`: the four little endian words of the 16 bytes of `seed`, or `seedFromU64 0`
if they are all zero. -/
def fromSeed (seed : ByteArray) : Xoshiro128PlusPlus :=
  let s : Xoshiro128PlusPlus :=
    ⟨Rng.readU32 seed 0, Rng.readU32 seed 4, Rng.readU32 seed 8, Rng.readU32 seed 12⟩
  if s.s0 = 0 && s.s1 = 0 && s.s2 = 0 && s.s3 = 0 then seedFromU64 0 else s

/-- `next_u32`. -/
@[inline] def nextU32 (s : Xoshiro128PlusPlus) : UInt32 × Xoshiro128PlusPlus :=
  let rotl (x : UInt32) (k : UInt32) : UInt32 := x <<< k ||| x >>> (32 - k)
  let res := rotl (s.s0 + s.s3) 7 + s.s0
  let t := s.s1 <<< 9
  let s2 := s.s2 ^^^ s.s0
  let s3 := s.s3 ^^^ s.s1
  let s1 := s.s1 ^^^ s2
  let s0 := s.s0 ^^^ s3
  (res, ⟨s0, s1, s2 ^^^ t, rotl s3 11⟩)

instance : Rng Xoshiro128PlusPlus where
  nextU32 := nextU32
  nextU64 := Rng.next64Via32 nextU32
  fillBytes := Rng.fillBytesVia32 nextU32

end Xoshiro128PlusPlus

end Random.Rust
