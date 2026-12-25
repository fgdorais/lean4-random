/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine

public section

/-! # Uniform floating point numbers

The ways in which libraries turn uniform words into uniform floating point numbers in `[0, 1)` or
nearby intervals:

- `dyadic x k`: `x * 2 ^ -k`, exact for `x < 2 ^ 53`. Most methods are of this form: the high 53
  bits of a 64-bit word (`float53`, as NumPy, Rust and Java's `nextDouble` with two words), the
  27 and 26 high bits of two 32-bit words (as Python and NumPy's legacy `RandomState`), or the high
  24 bits of a 32-bit word in single precision (`float24`, as Rust and NumPy).
- `float52`: the low 52 bits of a 64-bit word shifted right by 12 as the fraction of a double in
  `[1, 2)`, minus `1`, which gives multiples of `2 ^ -52`, as Julia and Rust's ranges.
  `float23` is its single precision version.
- `open01` and `openClosed01`: doubles in `(0, 1)` and `(0, 1]`, as Rust.
- `generateCanonical`: `std::generate_canonical` of C++ ([rand.util.canonical]), for any engine.
-/

namespace Random.Uniform

/-- `x * 2 ^ -k` as a double, exact for `x < 2 ^ 53`. -/
@[inline] def dyadic (x k : Nat) : Float := x.toFloat.scaleB (-k)

/-- The high 53 bits of `x`, over `2 ^ 53`. -/
@[inline] def float53 (x : UInt64) : Float := (x >>> 11).toFloat * (1.0 / 9007199254740992.0)

/-- The high 24 bits of `x`, over `2 ^ 24`, in single precision. -/
@[inline] def float24 (x : UInt32) : Float32 := (x >>> 8).toFloat32 * (1.0 / 16777216.0)

/-- The high 52 bits of `x` as the fraction of a double in `[1, 2)`, minus `1`. -/
@[inline] def float52 (x : UInt64) : Float :=
  Float.ofBits ((0x3ff0000000000000 : UInt64) ||| x >>> 12) - 1.0

/-- The high 23 bits of `x` as the fraction of a single in `[1, 2)`, minus `1`. -/
@[inline] def float23 (x : UInt32) : Float32 :=
  Float32.ofBits ((0x3f800000 : UInt32) ||| x >>> 9) - 1.0

/-- A double in `(0, 1)`: an odd multiple of `2 ^ -53`, from the high 52 bits of `x`. -/
@[inline] def open01 (x : UInt64) : Float :=
  Float.ofBits ((0x3ff0000000000000 : UInt64) ||| x >>> 12) - (1.0 - 1.1102230246251565e-16)

/-- A double in `(0, 1]`: one plus the high 53 bits of `x`, over `2 ^ 53`. -/
@[inline] def openClosed01 (x : UInt64) : Float :=
  (x >>> 11 + 1).toFloat * (1.0 / 9007199254740992.0)

section
variable [Engine σ α]

/-- The value of the next output minus the engine's minimum. -/
@[inline] def nextNat (s : σ) : Nat × σ :=
  let (x, s) := Engine.next s
  (Engine.toNat σ x - Engine.toNat σ (Engine.min σ), s)

/-- The number of outputs `k` of `generate_canonical` for `b` bits from an engine with `r` values:
`max 1 ⌈b / ⌊log₂ r⌋⌉`. -/
def canonicalCount (b r : Nat) : Nat := max 1 ((b + r.log2 - 1) / r.log2)

/-- `std::generate_canonical<double, 53>(g)`: the sum of `k` outputs, as doubles, scaled by powers
of the engine's range, over the `k`th power, computed in double precision; a result of `1` is
replaced by the largest double below `1`, as libstdc++ does. -/
def generateCanonical (s : σ) : Float × σ := Id.run do
  let r := Engine.range σ
  let rf := r.toFloat
  let mut sum : Float := 0.0
  let mut tmp : Float := 1.0
  let mut s := s
  for _ in [0:canonicalCount 53 r] do
    let (x, s') := nextNat s; s := s'
    sum := sum + x.toFloat * tmp
    tmp := tmp * rf
  let ret := sum / tmp
  return (if ret ≥ 1.0 then Float.ofBits 0x3fefffffffffffff else ret, s)

/-- `std::generate_canonical<float, 24>(g)`, in single precision. -/
def generateCanonical32 (s : σ) : Float32 × σ := Id.run do
  let r := Engine.range σ
  let rf := r.toFloat32
  let mut sum : Float32 := 0.0
  let mut tmp : Float32 := 1.0
  let mut s := s
  for _ in [0:canonicalCount 24 r] do
    let (x, s') := nextNat s; s := s'
    sum := sum + x.toFloat32 * tmp
    tmp := tmp * rf
  let ret := sum / tmp
  return (if ret ≥ 1.0 then Float32.ofBits 0x3f7fffff else ret, s)

end

end Random.Uniform
