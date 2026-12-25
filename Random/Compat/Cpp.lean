/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Distribution.Normal
public import Random.Uniform.Float
public import Random.Uniform.Int

public section

/-! # C++ distributions of libstdc++

The distributions of GCC's C++ standard library libstdc++, on any engine of the `Random.Engine`
class, which choose among the algorithms of `Random.Uniform` and `Random.Distribution` as
libstdc++ does: `uniformInt` (`std::uniform_int_distribution`),
`uniformReal` (`std::uniform_real_distribution<double>`), `NormalDistribution`
(`std::normal_distribution<double>`), `exponential`, `bernoulli` and `shuffle` (`std::shuffle`).
From the same engine, they give the same values as libstdc++ on 64-bit Linux.

The C++ standard specifies `std::seed_seq` and the engines, but not the distributions or
`std::shuffle`, so these differ between standard libraries: LLVM's libc++ and Microsoft's STL give
other values. The results of `uniformInt` and `shuffle` depend on the unsigned type in which
libstdc++ computes, the common type of the engine's `result_type` and of the distribution's type; on
64-bit Linux, the predefined engines have 64-bit `uint_fast32_t` and `uint_fast64_t`, so this is a
64-bit type except for 128-bit distributions. `std::generate_canonical` is
`Uniform.generateCanonical`, and `std::seed_seq` is `Random.SeedSeq`. `NormalDistribution` and
`exponential` call the C library's `log`, as libstdc++ does, so they agree when both run on the same
platform.

This follows libstdc++ of GCC 13.

Sample usage:
```
import Random.Compat.Cpp
import Random.Engine.MersenneTwister.MT19937

open Random Random.Cpp Random.MersenneTwister

#eval (uniformInt MT19937.init 1 6).1 -- 5
```
-/

namespace Random.Cpp
variable [Engine σ α]

/-- `uniform_int_distribution` in the unsigned type of `width` bits: a number at most `urange`.
Below the engine's range, this is Lemire's method for engines with 32-bit or 64-bit outputs, and
division for the others; beyond it, combining draws. -/
def uniformUnsigned (s : σ) (urange : Nat) (width : Nat := 64) : Nat × σ :=
  let urngrange := Engine.range σ - 1
  if urngrange > urange then
    let uerange := urange + 1
    if width = 64 && urngrange = 2 ^ 64 - 1 then Uniform.lemire Uniform.nextNat 64 uerange s
    else if urngrange = 2 ^ 32 - 1 then Uniform.lemire Uniform.nextNat 32 uerange s
    else Uniform.division Uniform.nextNat urngrange uerange s
  else if h : 0 < urngrange ∧ urngrange < urange then
    Uniform.combine (uniformUnsigned · (urange / (urngrange + 1)) width) Uniform.nextNat
      (urngrange + 1) urange width s
  else Uniform.nextNat s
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
  let (u, s) := Uniform.generateCanonical s
  (u * (b - a) + a, s)

/-- `std::exponential_distribution<double>(lambda)(g)`:
`-log(1 - generate_canonical()) / lambda`. -/
def exponential (s : σ) (lambda : Float := 1.0) : Float × σ :=
  let (u, s) := Uniform.generateCanonical s
  (-Float.log (1.0 - u) / lambda, s)

/-- `std::bernoulli_distribution(p)(g)`: whether `generate_canonical() < p`. -/
def bernoulli (s : σ) (p : Float := 0.5) : Bool × σ :=
  let (u, s) := Uniform.generateCanonical s
  (u < p, s)

/-- `std::normal_distribution<double>`: the second deviate of the last pair, if not used yet. -/
structure NormalDistribution where
  /-- The saved deviate, if any. -/
  saved : Option Float := none

/-- `std::normal_distribution<double>(mean, stddev)(g)`: a normal deviate by `Normal.polar`,
closed, with `generate_canonical`, each accepted pair giving two deviates; the first one returned
is the `y` deviate, and the `x` deviate is saved for the next call. -/
def NormalDistribution.sample (d : NormalDistribution) (s : σ) (mean : Float := 0.0)
    (stddev : Float := 1.0) : Float × NormalDistribution × σ :=
  match d.saved with
  | some z => (z * stddev + mean, {}, s)
  | none =>
    let ((x, y), s) := Normal.polar Uniform.generateCanonical Float.log true s
    (y * stddev + mean, ⟨some x⟩, s)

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
