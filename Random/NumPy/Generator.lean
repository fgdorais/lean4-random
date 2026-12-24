/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.NumPy.BitGenerator
public import Random.NumPy.Ziggurat
public import Std.Data.HashSet

public section

/-! # NumPy's `Generator`

`Random.NumPy.Generator` reproduces `numpy.random.Generator` on any of NumPy's bit generators, and
`defaultRng seed` is `numpy.random.default_rng(seed)`: from the same seed, `random`, `integers`,
`uniform`, `standardNormal`, `normal`, `standardExponential`, `exponential`, `shuffle`,
`permutation`, `choice` and `bytes` give the same values as NumPy, one value at a time: a call such
as `rng.random(3)` in NumPy is three calls of `random` here, and `rng.integers(0, 10, size=3)` is
three calls of `integers`.

The integer methods are those of the default `dtype=np.int64`. The normal and exponential samplers
are NumPy's ziggurat methods; their rare tail cases call the C library's `exp` and `log1p`, as NumPy
does, so they agree with NumPy when both run on the same platform.

This follows `numpy/random/_generator.pyx` and `numpy/random/src/distributions/distributions.c` of
NumPy 2.

Sample usage:
```
import Random.NumPy.Generator

open Random.NumPy

#eval (defaultRng 42).random.1 -- 0.773956
#eval (defaultRng 42).integers 0 10 |>.1 -- 0
```
-/

namespace Random.NumPy

namespace BitGenerator
variable [BitGenerator σ]

/-- `gen_mask`: the smallest mask `2 ^ k - 1` at least `x`. -/
def genMask (x : UInt64) : UInt64 :=
  let m := x ||| x >>> 1
  let m := m ||| m >>> 2
  let m := m ||| m >>> 4
  let m := m ||| m >>> 8
  let m := m ||| m >>> 16
  m ||| m >>> 32

/-- `random_interval(max)`: a word at most `max`, by masked rejection, from 32-bit words when `max`
fits in 32 bits. -/
def interval (s : σ) (max : UInt64) : UInt64 × σ :=
  if max = 0 then (0, s) else
  let mask := genMask max
  if max ≤ 0xFFFFFFFF then loop32 mask s else loop64 mask s
where
  /-- Masked rejection from 32-bit words. -/
  loop32 (mask : UInt64) (s : σ) : UInt64 × σ :=
    let (x, s) := next32 s
    let x := x.toUInt64 &&& mask
    if x > max then loop32 mask s else (x, s)
  partial_fixpoint
  /-- Masked rejection from 64-bit words. -/
  loop64 (mask : UInt64) (s : σ) : UInt64 × σ :=
    let (x, s) := next64 s
    let x := x &&& mask
    if x > max then loop64 mask s else (x, s)
  partial_fixpoint

/-- `buffered_bounded_lemire_uint32(rng)`: a word at most `rng < 2³² - 1` by Lemire's method. -/
def lemire32 (s : σ) (rng : UInt32) : UInt32 × σ :=
  let excl := rng + 1
  let (x, s) := next32 s
  let m := x.toUInt64 * excl.toUInt64
  if m.toUInt32 < excl then loop excl ((0xFFFFFFFF - rng) % excl) m s else ((m >>> 32).toUInt32, s)
where
  /-- Draw until the leftover is at least the threshold `t`. -/
  loop (excl t : UInt32) (m : UInt64) (s : σ) : UInt32 × σ :=
    if m.toUInt32 < t then
      let (x, s) := next32 s
      loop excl t (x.toUInt64 * excl.toUInt64) s
    else ((m >>> 32).toUInt32, s)
  partial_fixpoint

/-- `bounded_lemire_uint64(rng)`: a word at most `rng < 2⁶⁴ - 1` by Lemire's method. -/
def lemire64 (s : σ) (rng : UInt64) : UInt64 × σ :=
  let excl := rng + 1
  let (x, s) := next64 s
  if x * excl < excl then loop excl ((0xFFFFFFFFFFFFFFFF - rng) % excl) x s
  else (UInt64.mulHi x excl, s)
where
  /-- Draw until the leftover is at least the threshold `t`. -/
  loop (excl t : UInt64) (x : UInt64) (s : σ) : UInt64 × σ :=
    if x * excl < t then
      let (x, s) := next64 s
      loop excl t x s
    else (UInt64.mulHi x excl, s)
  partial_fixpoint

/-- Masked rejection from 32-bit words, as `buffered_bounded_masked_uint32`. -/
def masked32 (s : σ) (rng mask : UInt32) : UInt32 × σ :=
  let (x, s) := next32 s
  let x := x &&& mask
  if x > rng then masked32 s rng mask else (x, s)
partial_fixpoint

/-- Masked rejection from 64-bit words, as `bounded_masked_uint64`. -/
def masked64 (s : σ) (rng mask : UInt64) : UInt64 × σ :=
  let (x, s) := next64 s
  let x := x &&& mask
  if x > rng then masked64 s rng mask else (x, s)
partial_fixpoint

/-- `random_bounded_uint64(0, rng, mask, use_masked)`: a word at most `rng`, by Lemire's method or
by masked rejection, from 32-bit words when `rng` fits in 32 bits. -/
def bounded (s : σ) (rng : UInt64) (masked : Bool := false) : UInt64 × σ :=
  if rng = 0 then (0, s)
  else if rng ≤ 0xFFFFFFFF then
    if rng = 0xFFFFFFFF then let (x, s) := next32 s; (x.toUInt64, s)
    else if masked then
      let (x, s) := masked32 s rng.toUInt32 (genMask rng).toUInt32
      (x.toUInt64, s)
    else let (x, s) := lemire32 s rng.toUInt32; (x.toUInt64, s)
  else if rng = 0xFFFFFFFFFFFFFFFF then next64 s
  else if masked then masked64 s rng (genMask rng)
  else lemire64 s rng

/-- An integer from `low` to `high`, both included, as NumPy's 64-bit integer methods draw it; it
is `low` without drawing if `high ≤ low`. Both must fit in 64 bits, signed or unsigned. -/
def boundedInt (s : σ) (low high : Int) (masked : Bool := false) : Int × σ :=
  if high ≤ low then (low, s) else
  let (x, s) := bounded s (high - low).toNat.toUInt64 masked
  (low + x.toNat, s)

/-- `random_standard_normal`: a standard normal deviate by NumPy's ziggurat method. -/
def standardNormal (s : σ) : Float × σ :=
  let (r, s) := next64 s
  let idx := (r &&& 0xff).toNat
  let r := r >>> 8
  let rabs := (r >>> 1) &&& 0x000fffffffffffff
  let x := rabs.toFloat * Ziggurat.wi[idx]! * (if r &&& 1 = 0 then 1.0 else -1.0)
  if rabs < Ziggurat.ki[idx]! then (x, s)
  else if idx = 0 then tail (rabs >>> 8 &&& 1 = 1) s
  else
    let (u, s) := nextDouble s
    let f := Ziggurat.fi[idx]!
    if (Ziggurat.fi[idx - 1]! - f) * u + f < Float.exp (-0.5 * x * x) then (x, s)
    else standardNormal s
partial_fixpoint
where
  /-- The tail beyond `Ziggurat.norR`, with the sign `neg`. -/
  tail (neg : Bool) (s : σ) : Float × σ :=
    let (u, s) := nextDouble s
    let xx := -Ziggurat.norInvR * Float.log1p (-u)
    let (v, s) := nextDouble s
    let yy := -Float.log1p (-v)
    if yy + yy > xx * xx then (if neg then -(Ziggurat.norR + xx) else Ziggurat.norR + xx, s)
    else tail neg s
  partial_fixpoint

/-- `random_standard_exponential`: a standard exponential deviate by NumPy's ziggurat method. -/
def standardExponential (s : σ) : Float × σ :=
  let (ri, s) := next64 s
  let ri := ri >>> 3
  let idx := (ri &&& 0xff).toNat
  let ri := ri >>> 8
  let x := ri.toFloat * Ziggurat.we[idx]!
  if ri < Ziggurat.ke[idx]! then (x, s)
  else if idx = 0 then
    let (u, s) := nextDouble s
    (Ziggurat.expR - Float.log1p (-u), s)
  else
    let (u, s) := nextDouble s
    if (Ziggurat.fe[idx - 1]! - Ziggurat.fe[idx]!) * u + Ziggurat.fe[idx]! < Float.exp (-x)
    then (x, s) else standardExponential s
partial_fixpoint

end BitGenerator

/-- NumPy's `Generator` on a bit generator with states `σ`. -/
structure Generator (σ : Type) where
  /-- The bit generator. -/
  bitGenerator : σ

/-- `numpy.random.default_rng(seed)`: a `Generator` on `PCG64(seed)`. -/
def defaultRng (seed : Nat) : Generator PCG64 := ⟨.new seed⟩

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
  loop g x x.size
where
  /-- Shuffle the first `i` elements. -/
  loop (g : Generator σ) (x : Array α) : Nat → Array α × Generator σ
    | 0 | 1 => (x, g)
    | i+1 =>
      let (j, s) := BitGenerator.interval g.bitGenerator i.toUInt64
      loop ⟨s⟩ (x.swapIfInBounds i j.toNat) i

/-- `permutation(n)`: a random permutation of `0, …, n - 1`, as `shuffle(arange(n))`. -/
def permutation (g : Generator σ) (n : Nat) : Array Nat × Generator σ := g.shuffle (Array.range n)

/-- `_shuffle_int(n, first)`: for `i` from `n - 1` down to `first`, swap the element at `i` with the
one at an index at most `i` drawn by Lemire's method. -/
private def shuffleInt (g : Generator σ) (x : Array Nat) (first : Nat) : Array Nat × Generator σ :=
  loop g x x.size
where
  /-- Shuffle down to `first`, from `i`. -/
  loop (g : Generator σ) (x : Array Nat) : Nat → Array Nat × Generator σ
    | 0 => (x, g)
    | i+1 =>
      if i < first then (x, g) else
      let (j, s) := BitGenerator.bounded g.bitGenerator i.toUInt64
      loop ⟨s⟩ (x.swapIfInBounds i j.toNat) i

/-- `choice(n, size, replace=False)`: `size` distinct numbers below `n`. NumPy shuffles the tail of
`arange(n)` when `n > 10000` and `size > n // 50`, and otherwise uses Floyd's algorithm followed by
a shuffle. It is `range size` without drawing when `size > n`, where NumPy raises an error. -/
def choiceWithoutReplacement (g : Generator σ) (n size : Nat) : Array Nat × Generator σ :=
  if size > n then (Array.range size, g)
  else if n > 10000 && size > n / 50 then
    let (x, g) := shuffleInt g (Array.range n) (max (n - size) 1)
    (x.extract (n - size) n, g)
  else
    let (x, g) := floyd g (n - size) {} (.emptyWithCapacity size) size
    shuffleInt g x 1
where
  /-- Floyd's algorithm for `k` more numbers, the next one below `j + 1`. -/
  floyd (g : Generator σ) (j : Nat) (t : Std.HashSet Nat) (r : Array Nat) :
      Nat → Array Nat × Generator σ
    | 0 => (r, g)
    | k+1 =>
      let (v, s) := BitGenerator.bounded g.bitGenerator j.toUInt64
      let v := if v.toNat ∈ t then j else v.toNat
      floyd ⟨s⟩ (j + 1) (t.insert v) (r.push v) k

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

/-- `cdf.searchsorted(u, side='right')`: the number of elements of the sorted array `cdf` at most
`u`. -/
def searchSortedRight (cdf : Array Float) (u : Float) : Nat :=
  loop 0 cdf.size
where
  /-- Binary search in `[lo, hi)`. -/
  loop (lo hi : Nat) : Nat :=
    if lo < hi then
      let mid := (lo + hi) / 2
      if cdf[mid]! ≤ u then loop (mid + 1) hi else loop lo mid
    else lo
  termination_by hi - lo

/-- The normalized running sums `cdf = p.cumsum(); cdf /= cdf[-1]` of NumPy's `choice`. -/
def cdf (p : Array Float) : Array Float :=
  let c := (p.foldl (init := (#[], 0.0)) fun (c, t) x =>
    let t := if c.isEmpty then x else t + x
    (c.push t, t)).1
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
      loop c g (r.push a[searchSortedRight c u]!) k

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
