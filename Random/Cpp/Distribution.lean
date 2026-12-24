/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine

public section

/-! # C++ distributions of libstdc++

`std::generate_canonical` and the distributions of GCC's C++ standard library libstdc++, on any
engine of the `Random.Engine` class: `uniformInt` (`std::uniform_int_distribution`),
`uniformReal` (`std::uniform_real_distribution<double>`), `NormalDistribution`
(`std::normal_distribution<double>`), `exponential`, `bernoulli` and `shuffle` (`std::shuffle`).
From the same engine, they give the same values as libstdc++ on 64-bit Linux.

The C++ standard specifies `std::seed_seq` and the engines, but not the distributions or
`std::shuffle`, so these differ between standard libraries: LLVM's libc++ and Microsoft's STL give
other values. The results of `uniformInt` and `shuffle` depend on the unsigned type in which
libstdc++ computes, the common type of the engine's `result_type` and of the distribution's type;
on 64-bit Linux, the predefined engines have 64-bit `uint_fast32_t` and `uint_fast64_t`, so this is
a 64-bit type except for 128-bit distributions. `NormalDistribution` and `exponential` call the C
library's `log`, as libstdc++ does, so they agree when both run on the same platform.

This follows libstdc++ of GCC 13.

Sample usage:
```
import Random.Cpp.Distribution
import Random.MersenneTwister.MT19937

open Random Random.Cpp Random.MersenneTwister

#eval (uniformInt MT19937.init 1 6).1 -- 5
```
-/

namespace Random.Cpp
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
replaced by the largest double below `1`. -/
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

/-- `_S_nd`: Lemire's method for a number below `range < 2 ^ w` with words of `w` bits and a
`2w`-bit product. -/
def lemire (s : σ) (w range : Nat) : Nat × σ :=
  let (x, s) := nextNat s
  let p := x * range
  if p % 2 ^ w < range then loop ((2 ^ w - range) % range) p s else (p / 2 ^ w, s)
where
  /-- Draw until the low part of `p` is at least `t`. -/
  loop (t p : Nat) (s : σ) : Nat × σ :=
    if p % 2 ^ w < t then
      let (x, s) := nextNat s
      loop t (x * range) s
    else (p / 2 ^ w, s)
  partial_fixpoint

/-- Downscaling by division: draw until below `range * scaling`, then divide by `scaling`. -/
def downscale (s : σ) (scaling past : Nat) : Nat × σ :=
  let (x, s) := nextNat s
  if x ≥ past then downscale s scaling past else (x / scaling, s)
partial_fixpoint

/-- The upscaling loop of `uniform_int_distribution` for `urange` beyond the engine's range: a high
part from `inner`, times `uerngrange`, plus one output, retried on overflow of `width` bits or when
above `urange`. -/
def upscale (inner : σ → Nat × σ) (uerngrange urange width : Nat) (s : σ) : Nat × σ :=
  let (h, s) := inner s
  let tmp := uerngrange * h % 2 ^ width
  let (x, s) := nextNat s
  let ret := (tmp + x) % 2 ^ width
  if ret > urange || ret < tmp then upscale inner uerngrange urange width s else (ret, s)
partial_fixpoint

/-- `uniform_int_distribution` in the unsigned type of `width` bits: a number at most `urange`.
Below the engine's range, this is Lemire's method for engines with 32-bit or 64-bit outputs, and
downscaling by division for the others; beyond it, upscaling. -/
def uniformUnsigned (s : σ) (urange : Nat) (width : Nat := 64) : Nat × σ :=
  let urngrange := Engine.range σ - 1
  if urngrange > urange then
    let uerange := urange + 1
    if width = 64 && urngrange = 2 ^ 64 - 1 then lemire s 64 uerange
    else if urngrange = 2 ^ 32 - 1 then lemire s 32 uerange
    else
      let scaling := urngrange / uerange
      downscale s scaling (uerange * scaling)
  else if h : 0 < urngrange ∧ urngrange < urange then
    upscale (uniformUnsigned · (urange / (urngrange + 1)) width) (urngrange + 1) urange width s
  else nextNat s
termination_by urange
decreasing_by exact Nat.div_lt_self (by lia) (by lia)

/-- `std::uniform_int_distribution<T>(a, b)(g)`: an integer from `a` to `b`, both included,
computed in an unsigned type of `width` bits, which is `64` for the predefined engines on 64-bit
Linux. It is `a` without drawing if `b < a`. -/
def uniformInt (s : σ) (a b : Int) (width : Nat := 64) : Int × σ :=
  if b < a then (a, s) else
  let (x, s) := uniformUnsigned s (b - a).toNat width
  (a + x, s)

/-- `std::uniform_real_distribution<double>(a, b)(g)`: `generate_canonical() * (b - a) + a`. -/
def uniformReal (s : σ) (a : Float := 0.0) (b : Float := 1.0) : Float × σ :=
  let (u, s) := generateCanonical s
  (u * (b - a) + a, s)

/-- `std::exponential_distribution<double>(lambda)(g)`:
`-log(1 - generate_canonical()) / lambda`. -/
def exponential (s : σ) (lambda : Float := 1.0) : Float × σ :=
  let (u, s) := generateCanonical s
  (-Float.log (1.0 - u) / lambda, s)

/-- `std::bernoulli_distribution(p)(g)`: whether `generate_canonical() < p`. -/
def bernoulli (s : σ) (p : Float := 0.5) : Bool × σ :=
  let (u, s) := generateCanonical s
  (u < p, s)

/-- `std::normal_distribution<double>`: the second deviate of the last pair, if not used yet. -/
structure NormalDistribution where
  /-- The saved deviate, if any. -/
  saved : Option Float := none

/-- `std::normal_distribution<double>(mean, stddev)(g)`: a normal deviate by the polar method of
Marsaglia, each accepted pair giving two deviates; the first one returned is the `y` deviate, and
the `x` deviate is saved for the next call. -/
def NormalDistribution.sample (d : NormalDistribution) (s : σ) (mean : Float := 0.0)
    (stddev : Float := 1.0) : Float × NormalDistribution × σ :=
  match d.saved with
  | some z => (z * stddev + mean, {}, s)
  | none =>
    let (x, y, r2, s) := loop s
    let mult := Float.sqrt (-2.0 * Float.log r2 / r2)
    (y * mult * stddev + mean, ⟨some (x * mult)⟩, s)
where
  /-- Draw until `0 < x² + y² ≤ 1`. -/
  loop (s : σ) : Float × Float × Float × σ :=
    let (u, s) := generateCanonical s
    let (v, s) := generateCanonical s
    let x := 2.0 * u - 1.0
    let y := 2.0 * v - 1.0
    let r2 := x * x + y * y
    if r2 > 1.0 || r2 == 0.0 then loop s else (x, y, r2, s)
  partial_fixpoint

/-- `std::shuffle(first, last, g)`: when the engine's range is at least the square of the size,
libstdc++ draws the positions of two swaps at once, as the quotient and remainder of one
`uniform_int_distribution` draw; otherwise one swap per draw, for `i` from `1` to `size - 1`. -/
def shuffle (s : σ) (a : Array β) : Array β × σ := Id.run do
  let n := a.size
  if n = 0 then return (a, s)
  let mut a := a
  let mut s := s
  let urngrange := Engine.range σ - 1
  if urngrange / n ≥ n then
    let mut i := 1
    if n % 2 = 0 then
      let (j, s') := uniformUnsigned s 1; s := s'
      a := a.swapIfInBounds i j
      i := i + 1
    while i < n do
      let b0 := i + 1
      let (x, s') := uniformUnsigned s (b0 * (b0 + 1) - 1); s := s'
      a := a.swapIfInBounds i (x / (b0 + 1))
      a := a.swapIfInBounds (i + 1) (x % (b0 + 1))
      i := i + 2
  else
    for i in [1:n] do
      let (j, s') := uniformUnsigned s i; s := s'
      a := a.swapIfInBounds i j
  return (a, s)

end Random.Cpp
