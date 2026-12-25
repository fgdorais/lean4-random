/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Distribution.Normal
public import Random.Engine.MersenneTwister.MT19937
public import Random.Sample.Choose
public import Random.Uniform.Int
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

/-- The RNG with the seed vector `.Random.seed`, for the kind `"Mersenne-Twister"`: the kind code
(`10403` for the default kinds), the position `mti` and the 624 words of the state of the reference
implementation (see `MersenneTwister.MT19937.ofBlock`), as R's signed integers. The kind code is
ignored. As in R, `mti ≤ 0` counts as `624`. R reseeds the generator for `mti = 625`, and when all
the words are `0`, which this doesn't do. -/
def ofRandomSeed (seed : Vector Int32 626) : RNG :=
  let pos := if seed[1] ≤ 0 then 624 else seed[1].toNatClampNeg
  ⟨.ofBlock (Vector.ofFn fun i => seed[i.val + 2].toUInt32) pos⟩

/-- The seed vector `.Random.seed` of the RNG, with the kind code `kind`: see `ofRandomSeed`. -/
def randomSeed (s : RNG) (kind : Int32 := 10403) : Vector Int32 626 :=
  let (key, pos) := s.mt.toBlock
  Vector.ofFn fun i =>
    if h : 2 ≤ i.val then key[i.val - 2].toInt32 else if i.val = 0 then kind else pos.toInt32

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
AS 241, as `Normal.quantile`. -/
@[inline] def qnorm (p : Float) : Float := Normal.quantile p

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
  if n = 0 then (0, s) else
  Uniform.rejection (fun k s => s.rbits k) (Float.log2 n.toFloat).ceil.toUInt64.toNat n s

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
    let (x, s) := Choose.pool (fun n s => s.unifIndex n) n size s
    (x.map (· + 1), s)
where
  /-- Draw `k` more numbers. -/
  withReplacement (s : RNG) (r : Array Nat) : Nat → Array Nat × RNG
    | 0 => (r, s)
    | k+1 =>
      let (j, s) := s.unifIndex n
      withReplacement s (r.push (j + 1)) k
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
