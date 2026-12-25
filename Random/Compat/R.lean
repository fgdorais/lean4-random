/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.MersenneTwister.MT19937
public import Std.Data.HashSet

public section

/-! # R's random numbers

`Random.R.RNG` reproduces the random numbers of R with its default generators: `"Mersenne-Twister"`
for uniform numbers, `"Inversion"` for normal numbers and `"Rejection"` for sampling, the defaults
since R 3.6.0. From the same seed, `setSeed`, `runif`, `rnorm` and `sample` give the same values as
R's `set.seed`, `runif`, `rnorm` and `sample`, one value at a time: a call such as `runif(3)` in R
is three calls of `runif` here.

R seeds MT19937 in its own way: `set.seed(seed)` scrambles the seed with 50 steps of the linear
congruential generator `x ↦ 69069 x + 1` modulo `2³²`, and the next 624 steps fill the state. The
uniform numbers are the 32-bit outputs times `2⁻³²`, except that `0` is replaced by `2⁻³³`.

All functions follow the R sources (`src/main/RNG.c`, `src/main/random.c`, `src/nmath/snorm.c` and
`src/nmath/qnorm.c`). `rnorm` calls the C library's `log` and `sqrt`, as R does, so it agrees with R
when both run on the same platform.

Sample usage:
```
import Random.Compat.R

open Random.R

#eval (RNG.setSeed 42).runif.1 -- 0.914806
#eval ((RNG.setSeed 42).sample 10 3).1 -- #[1, 5, 10]
```
-/

namespace Random.R
open Random.MersenneTwister

/-- The state of R's random number generator, of kind `"Mersenne-Twister"`. -/
structure RNG where
  /-- The Mersenne Twister. -/
  mt : MT19937

namespace RNG

/-- One step of the scrambling generator of `set.seed`. -/
private def lcg (x : UInt32) : UInt32 := 69069 * x + 1

/-- `n` steps of the scrambling generator of `set.seed`. -/
private def scramble (x : UInt32) : Nat → UInt32
  | 0 => x
  | n+1 => scramble (lcg x) n

/-- Push the next `n` steps of the scrambling generator of `set.seed` after `x`. -/
private def fill (x : UInt32) (v : Array UInt32) : Nat → Array UInt32
  | 0 => v
  | n+1 => fill (lcg x) (v.push (lcg x)) n

private theorem size_fill (x : UInt32) (v : Array UInt32) (n : Nat) :
    (fill x v n).size = v.size + n := by
  induction n generalizing x v with
  | zero => rfl
  | succ n ih => simp only [fill, ih, Array.size_push]; lia

/-- `set.seed(seed)`: 50 steps of `x ↦ 69069 x + 1` scramble the seed, taken modulo `2³²`, and the
next 625 steps fill R's seed vector, whose last 624 words are the state of MT19937. -/
def setSeed (seed : Int) : RNG :=
  let x := scramble (seed % 2 ^ 32).toNat.toUInt32 51
  ⟨MT19937.ofVector ⟨fill x #[] 624, size_fill ..⟩ 0⟩

instance : Inhabited RNG := ⟨setSeed 0⟩

/-- `unif_rand()`: a uniform number in `(0, 1)`, the next 32-bit word times `2⁻³²`, with `0`
replaced by `2⁻³³`. -/
def unifRand (s : RNG) : Float × RNG :=
  let (x, mt) := s.mt.next
  let x := x.toFloat * 2.3283064365386963e-10
  let x := if x ≤ 0.0 then 0.5 * 2.328306437080797e-10
    else if 1.0 - x ≤ 0.0 then 1.0 - 0.5 * 2.328306437080797e-10 else x
  (x, ⟨mt⟩)

/-- `runif(1, a, b)`: a uniform number between `a` and `b`. It is `a` without drawing if `a = b`. -/
def runif (s : RNG) (a : Float := 0.0) (b : Float := 1.0) : Float × RNG :=
  if a == b then (a, s) else
  let (u, s) := s.unifRand
  (a + (b - a) * u, s)

/-- `qnorm(p)`: the quantile function of the standard normal distribution, by Wichura's algorithm
AS 241, for `0 < p < 1`; it is `-∞` for `p ≤ 0` and `∞` for `p ≥ 1`. R uses other formulas when
`min p (1 - p) < exp (-729)`, which `rnorm` never needs; here they are cut off at `-∞` and `∞`. -/
def qnorm (p : Float) : Float :=
  if p ≤ 0.0 then -Float.inf else if p ≥ 1.0 then Float.inf else
  let q := p - 0.5
  if q.abs ≤ 0.425 then
    let r := 0.180625 - q * q
    q * (((((((r * 2509.0809287301226727 +
      33430.575583588128105) * r + 67265.770927008700853) * r +
      45921.953931549871457) * r + 13731.693765509461125) * r +
      1971.5909503065514427) * r + 133.14166789178437745) * r +
      3.387132872796366608)
    / (((((((r * 5226.495278852854561 +
      28729.085735721942674) * r + 39307.89580009271061) * r +
      21213.794301586595867) * r + 5394.1960214247511077) * r +
      687.1870074920579083) * r + 42.313330701600911252) * r + 1.0)
  else
    let r := Float.sqrt (-Float.log (if q > 0.0 then 0.5 - p + 0.5 else p))
    let val :=
      if r ≤ 5.0 then
        let r := r + -1.6
        (((((((r * 7.7454501427834140764e-4 +
          0.0227238449892691845833) * r + 0.24178072517745061177) *
          r + 1.27045825245236838258) * r +
          3.64784832476320460504) * r + 5.7694972214606914055) *
          r + 4.6303378461565452959) * r +
          1.42343711074968357734)
        / (((((((r *
          1.05075007164441684324e-9 + 5.475938084995344946e-4) *
          r + 0.0151986665636164571966) * r +
          0.14810397642748007459) * r + 0.68976733498510000455) *
          r + 1.6763848301838038494) * r +
          2.05319162663775882187) * r + 1.0)
      else if r ≤ 27.0 then
        let r := r + -5.0
        (((((((r * 2.01033439929228813265e-7 +
          2.71155556874348757815e-5) * r +
          0.0012426609473880784386) * r + 0.026532189526576123093) *
          r + 0.29656057182850489123) * r +
          1.7848265399172913358) * r + 5.4637849111641143699) *
          r + 6.6579046435011037772)
        / (((((((r *
          2.04426310338993978564e-15 + 1.4215117583164458887e-7) *
          r + 1.8463183175100546818e-5) * r +
          7.868691311456132591e-4) * r + 0.0148753612908506148525)
          * r + 0.13692988092273580531) * r +
          0.59983220655588793769) * r + 1.0)
      else Float.inf
    if q < 0.0 then -val else val

/-- `norm_rand()`: a standard normal number by inversion, `qnorm(u / 2²⁷)` where
`u = ⌊2²⁷ u₁⌋ + u₂` for two uniform numbers `u₁` and `u₂`. -/
def normRand (s : RNG) : Float × RNG :=
  let (u₁, s) := s.unifRand
  let (u₂, s) := s.unifRand
  let u := (134217728.0 * u₁).floor + u₂
  (0.0 + 1.0 * qnorm (u / 134217728.0), s)

/-- `rnorm(1, mean, sd)`: a normal number with mean `mean` and standard deviation `sd`. It is `mean`
without drawing if `sd = 0` or `mean` is infinite. -/
def rnorm (s : RNG) (mean : Float := 0.0) (sd : Float := 1.0) : Float × RNG :=
  if sd == 0.0 || !mean.isFinite then (mean, s) else
  let (z, s) := s.normRand
  (mean + sd * z, s)

/-- A natural number below `2 ^ bits`, from `⌊bits / 16⌋ + 1` uniform numbers giving 16 bits each,
the first ones most significant, of which the low `bits` bits are kept. -/
def rbits (s : RNG) (bits : Nat) : Nat × RNG :=
  let (v, s) := loop s (bits / 16 + 1) 0
  ((v &&& ((1 : UInt64) <<< bits.toUInt64) - 1).toNat, s)
where
  /-- Shift in `k` more chunks of 16 bits. -/
  loop (s : RNG) : Nat → UInt64 → UInt64 × RNG
    | 0, v => (v, s)
    | k+1, v =>
      let (u, s) := s.unifRand
      loop s k (65536 * v + (u * 65536.0).floor.toUInt64)

/-- `R_unif_index(n)`: a natural number below `n`, by drawing `rbits(⌈log₂ n⌉)` until it is below
`n`. It is `0` without drawing if `n = 0`. -/
def unifIndex (s : RNG) (n : Nat) : Nat × RNG :=
  if n = 0 then (0, s) else loop s ((Float.log2 n.toFloat).ceil.toUInt64.toNat)
where
  /-- Draw until below `n`. -/
  loop (s : RNG) (bits : Nat) : Nat × RNG :=
    let (v, s) := s.rbits bits
    if v < n then (v, s) else loop s bits
  partial_fixpoint

/-- `sample.int(n, size, replace)` and `sample(n, size, replace)` for a number `n`: `size` numbers
from `1` to `n`, distinct unless `replace` is true. Without replacement, R takes them from a list of
the remaining numbers, except for `n > 10⁷` and `size ≤ n / 2`, where it draws numbers until they
are new, at most 100 times each. It is the first `size` numbers without drawing when `replace` is
false and `size > n`, where R raises an error. -/
def sample (s : RNG) (n : Nat) (size : Nat := n) (replace : Bool := false) : Array Nat × RNG :=
  if replace || size < 2 then
    withReplacement s (.emptyWithCapacity size) size
  else if size > n then ((Array.range size).map (· + 1), s)
  else if n > 10000000 && 2 * size ≤ n then
    hashed s (.emptyWithCapacity size) {} size
  else
    withoutReplacement s (Array.range n) (.emptyWithCapacity size) size
where
  /-- Draw `k` more numbers. -/
  withReplacement (s : RNG) (r : Array Nat) : Nat → Array Nat × RNG
    | 0 => (r, s)
    | k+1 =>
      let (j, s) := s.unifIndex n
      withReplacement s (r.push (j + 1)) k
  /-- Draw `k` more numbers from the remaining numbers `x`. -/
  withoutReplacement (s : RNG) (x r : Array Nat) : Nat → Array Nat × RNG
    | 0 => (r, s)
    | k+1 =>
      let (j, s) := s.unifIndex x.size
      withoutReplacement s ((x.setIfInBounds j x.back!).pop) (r.push (x[j]! + 1)) k
  /-- Draw `k` more numbers not in `t`, trying at most 100 times each. -/
  hashed (s : RNG) (r : Array Nat) (t : Std.HashSet Nat) : Nat → Array Nat × RNG
    | 0 => (r, s)
    | k+1 =>
      let (j, s) := fresh s t 100
      hashed s (r.push j) (t.insert j) k
  /-- Draw a number not in `t`, trying at most `m` times; the last one if all are in `t`. -/
  fresh (s : RNG) (t : Std.HashSet Nat) : Nat → Nat × RNG
    | 0 => (0, s)
    | m+1 =>
      let (j, s) := s.unifIndex n
      if j + 1 ∉ t || m = 0 then (j + 1, s) else fresh s t m

/-- `sample(x, size, replace)` for a vector `x`: the elements of `x` at the indices
`sample(length(x), size, replace)`. -/
def sampleArray [Inhabited α] (s : RNG) (x : Array α) (size : Nat := x.size)
    (replace : Bool := false) : Array α × RNG :=
  let (i, s) := s.sample x.size size replace
  (i.map fun i => x[i - 1]!, s)

end RNG

end Random.R
