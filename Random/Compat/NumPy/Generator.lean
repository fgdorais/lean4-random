/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Compat.NumPy.BitGenerator
public import Random.Distribution.Ziggurat.NumPy
public import Random.Sample.Choose
public import Random.Sample.Shuffle
public import Random.Uniform.Int

public section

/-! # NumPy's `Generator`

`Random.NumPy.Generator` reproduces `numpy.random.Generator` on any of NumPy's bit generators, and
`defaultRng seed` is `numpy.random.default_rng(seed)`: from the same seed, `random`, `integers`,
`uniform`, `standardNormal`, `normal`, `standardExponential`, `exponential`, `shuffle`,
`permutation`, `choice` and `bytes` give the same values as NumPy, one value at a time: a call such
as `rng.random(3)` in NumPy is three calls of `random` here, and `rng.integers(0, 10, size=3)` is
three calls of `integers`.

The integer methods are those of the default `dtype=np.int64`, by Lemire's method or masked
rejection. The normal and exponential samplers are the integer ziggurat methods of
`Random.Distribution.Ziggurat` with NumPy's tables; their rare tail cases call the C library's
`exp` and `log1p`, as NumPy does, so they agree with NumPy when both run on the same platform.

This follows `numpy/random/_generator.pyx` and `numpy/random/src/distributions/distributions.c` of
NumPy 2.

Sample usage:
```
import Random.Compat.NumPy.Generator

open Random.NumPy

#eval (defaultRng 42).random.1 -- 0.773956
#eval (defaultRng 42).integers 0 10 |>.1 -- 0
```
-/

namespace Random.NumPy

namespace BitGenerator
variable [BitGenerator σ]

/-- The words of `next32` as natural numbers. -/
@[inline] def word32 (s : σ) : Nat × σ := let (x, s) := next32 s; (x.toNat, s)

/-- The words of `next64` as natural numbers. -/
@[inline] def word64 (s : σ) : Nat × σ := let (x, s) := next64 s; (x.toNat, s)

/-- Masked rejection: a word at most `max`, by `Uniform.rejection` with the low bits of words from
`word`, as `random_interval`, `buffered_bounded_masked_uint32` and `bounded_masked_uint64`. -/
@[inline] def masked (word : σ → Nat × σ) (max : Nat) (s : σ) : Nat × σ :=
  Uniform.rejection (fun k s => let (x, s) := word s; (x % 2 ^ k, s)) (max.log2 + 1) (max + 1) s

/-- `random_interval(max)`: a word at most `max`, by masked rejection, from 32-bit words when `max`
fits in 32 bits. -/
def interval (s : σ) (max : Nat) : Nat × σ :=
  if max = 0 then (0, s)
  else if max < 2 ^ 32 then masked word32 max s else masked word64 max s

/-- `random_bounded_uint64(0, rng, mask, use_masked)`: a word at most `rng`, by Lemire's method or
by masked rejection, from 32-bit words when `rng` fits in 32 bits. -/
def bounded (s : σ) (rng : Nat) (useMasked : Bool := false) : Nat × σ :=
  if rng = 0 then (0, s)
  else if rng < 2 ^ 32 then
    if rng = 2 ^ 32 - 1 then word32 s
    else if useMasked then masked word32 rng s
    else Uniform.lemire word32 32 (rng + 1) s
  else if rng = 2 ^ 64 - 1 then word64 s
  else if useMasked then masked word64 rng s
  else Uniform.lemire word64 64 (rng + 1) s

/-- An integer from `low` to `high`, both included, as NumPy's 64-bit integer methods draw it; it
is `low` without drawing if `high ≤ low`. Both must fit in 64 bits, signed or unsigned. -/
def boundedInt (s : σ) (low high : Int) (masked : Bool := false) : Int × σ :=
  if high ≤ low then (low, s) else
  let (x, s) := bounded s (high - low).toNat masked
  (low + x, s)

/-- `random_standard_normal`: a standard normal deviate by NumPy's ziggurat method. The low 8 bits
of a word give the layer, the next bit the sign, and the next 52 bits the integer. -/
def standardNormal (s : σ) : Float × σ :=
  Ziggurat.intNormal Ziggurat.numpyNormal next64 nextDouble
    (fun r => ((r &&& 0xff).toNat, r >>> 8 &&& 1 = 1, r >>> 9 &&& 0x000fffffffffffff)) s

/-- `random_standard_exponential`: a standard exponential deviate by NumPy's ziggurat method. Bits
`3` to `10` of a word give the layer, and the high 53 bits the integer. -/
def standardExponential (s : σ) : Float × σ :=
  Ziggurat.intExponential Ziggurat.numpyExponential next64 nextDouble
    (fun r => ((r >>> 3 &&& 0xff).toNat, r >>> 11)) s

end BitGenerator

/-- NumPy's `Generator` on a bit generator with states `σ`. -/
structure Generator (σ : Type) where
  /-- The bit generator. -/
  bitGenerator : σ

/-- `numpy.random.default_rng(seed)`: a `Generator` on `PCG64(seed)`. -/
def defaultRng (seed : Nat) : Generator PCG64 := ⟨PCG64.new seed⟩

namespace Generator
variable [BitGenerator σ]

/-- Lift a function of bit generators. -/
@[inline] private def lift (f : σ → α × σ) (g : Generator σ) : α × Generator σ :=
  let (x, s) := f g.bitGenerator
  (x, ⟨s⟩)

/-- `random()`: a double in `[0, 1)`. -/
def random (g : Generator σ) : Float × Generator σ := lift BitGenerator.nextDouble g

/-- `integers(low, high, endpoint=endpoint)`: an integer from `low` up to `high`, which is included
only if `endpoint` is true, by Lemire's method. It is `low` without drawing for an empty range,
where NumPy raises an error. -/
def integers (g : Generator σ) (low high : Int) (endpoint : Bool := false) : Int × Generator σ :=
  lift (BitGenerator.boundedInt · low (if endpoint then high else high - 1)) g

/-- `uniform(low, high)`: `low + (high - low) * random()`. -/
def uniform (g : Generator σ) (low : Float := 0.0) (high : Float := 1.0) : Float × Generator σ :=
  let (u, g) := g.random
  (low + (high - low) * u, g)

/-- `standard_normal()`: a standard normal deviate, by NumPy's ziggurat method. -/
def standardNormal (g : Generator σ) : Float × Generator σ := lift BitGenerator.standardNormal g

/-- `normal(loc, scale)`: `loc + scale * standard_normal()`. -/
def normal (g : Generator σ) (loc : Float := 0.0) (scale : Float := 1.0) : Float × Generator σ :=
  let (z, g) := g.standardNormal
  (loc + scale * z, g)

/-- `standard_exponential()`: a standard exponential deviate, by NumPy's ziggurat method. -/
def standardExponential (g : Generator σ) : Float × Generator σ :=
  lift BitGenerator.standardExponential g

/-- `exponential(scale)`: `scale * standard_exponential()`. -/
def exponential (g : Generator σ) (scale : Float := 1.0) : Float × Generator σ :=
  let (e, g) := g.standardExponential
  (scale * e, g)

/-- `shuffle(x)`: for `i` from `x.size - 1` down to `1`, swap the element at `i` with the one at
`random_interval(i)`. -/
def shuffle (g : Generator σ) (x : Array α) : Array α × Generator σ :=
  let (x, s) := Shuffle.fisherYates (fun n s => BitGenerator.interval s (n - 1)) x g.bitGenerator
  (x, ⟨s⟩)

/-- `permutation(n)`: a random permutation of `0, …, n - 1`, as `shuffle(arange(n))`. -/
def permutation (g : Generator σ) (n : Nat) : Array Nat × Generator σ := g.shuffle (Array.range n)

/-- `_shuffle_int(n, first)`: for `i` from `n - 1` down to `first`, swap the element at `i` with the
one at an index at most `i` drawn by Lemire's method. -/
private def shuffleInt (g : Generator σ) (x : Array Nat) (first : Nat) : Array Nat × Generator σ :=
  let (x, s) := Shuffle.fisherYates (fun n s => BitGenerator.bounded s (n - 1)) x g.bitGenerator
    first
  (x, ⟨s⟩)

/-- `choice(n, size, replace=False)`: `size` distinct numbers below `n`. NumPy shuffles the tail of
`arange(n)` when `n > 10000` and `size > n // 50`, and otherwise uses Floyd's algorithm followed by
a shuffle. It is `range size` without drawing when `size > n`, where NumPy raises an error. -/
def choiceWithoutReplacement (g : Generator σ) (n size : Nat) : Array Nat × Generator σ :=
  if size > n then (Array.range size, g)
  else if n > 10000 && size > n / 50 then
    let (x, g) := shuffleInt g (Array.range n) (max (n - size) 1)
    (x.extract (n - size) n, g)
  else
    let (x, s) := Choose.floyd (fun n s => BitGenerator.bounded s (n - 1)) n size g.bitGenerator
    shuffleInt ⟨s⟩ x 1

/-- `choice(a, size, replace)`: `size` elements of `a`, with or without replacement. It is the first
`size` elements of `a` without drawing when `replace` is false and `size > a.size`, where NumPy
raises an error. -/
def choice [Inhabited α] (g : Generator σ) (a : Array α) (size : Nat) (replace : Bool := true) :
    Array α × Generator σ :=
  if replace then loop g (.emptyWithCapacity size) size else
  let (idx, g) := g.choiceWithoutReplacement a.size size
  (idx.map (a[·]!), g)
where
  /-- Draw `k` more elements. -/
  loop (g : Generator σ) (r : Array α) : Nat → Array α × Generator σ
    | 0 => (r, g)
    | k+1 =>
      let (i, g) := g.integers 0 a.size
      loop g (r.push a[i.toNat]!) k

/-- The normalized running sums `cdf = p.cumsum(); cdf /= cdf[-1]` of NumPy's `choice`. -/
def cdf (p : Array Float) : Array Float :=
  let c := Choose.cumulativeSums p
  let total := c.back!
  c.map (· / total)

/-- `choice(a, size, p=p)`: `size` elements of `a` with replacement, the `i`th one with probability
`p[i]`, by `searchsorted` of `random()` in the normalized running sums of `p`. -/
def choiceWeighted [Inhabited α] (g : Generator σ) (a : Array α) (p : Array Float) (size : Nat) :
    Array α × Generator σ :=
  loop (cdf p) g (.emptyWithCapacity size) size
where
  /-- Draw `k` more elements. -/
  loop (c : Array Float) (g : Generator σ) (r : Array α) : Nat → Array α × Generator σ
    | 0 => (r, g)
    | k+1 =>
      let (u, g) := g.random
      loop c g (r.push a[Choose.bisectRight c u]!) k

/-- `bytes(n)`: the little endian bytes of `⌈n / 4⌉` 32-bit words. -/
def bytes (g : Generator σ) (n : Nat) : ByteArray × Generator σ :=
  loop g n (.emptyWithCapacity n)
where
  /-- Fill `n` more bytes. -/
  loop (g : Generator σ) (n : Nat) (b : ByteArray) : ByteArray × Generator σ :=
    if n = 0 then (b, g) else
    let (x, s) := BitGenerator.next32 g.bitGenerator
    let k := min n 4
    let b := (List.range k).foldl (fun b i => b.push (x >>> (8 * i).toUInt32).toUInt8) b
    loop ⟨s⟩ (n - k) b
  termination_by n
  decreasing_by lia

end Generator

end Random.NumPy
