/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Init

public section

/-! # The ziggurat method

The ziggurat method of Marsaglia and Tsang for normal and exponential deviates, in the two forms
that libraries use, with their tables as parameters:

- `IntTables` with `intNormal` and `intExponential`: the form of Marsaglia and Tsang's `rnorrexp`,
  which compares the integer part of a word with a table of bounds, as NumPy's `Generator` and
  Julia's `randn` and `randexp`. The libraries differ in the tables and in which bits of the word
  give the layer, the sign and the integer, which is the parameter `split`.
- `FloatTables` with `floatZiggurat`: the form of Doornik's `ZIGNOR`, which compares doubles, as
  Rust's `rand_distr`.

The tables of each library are in `Random.Distribution.Ziggurat.*`.

### References:

- Marsaglia, George and Tsang, Wai Wan (2000), [**The Ziggurat Method for Generating Random
  Variables**](https://doi.org/10.18637/jss.v005.i08), J. Stat. Softw. 5, No. 8, 1-7.

- Doornik, Jurgen A. (2005), **An Improved Ziggurat Method to Generate Normal Random Samples**,
  technical report, University of Oxford.
-/

namespace Random.Ziggurat

/-- Ziggurat tables with integer bounds: for each layer `i`, an integer `x` is accepted at once if
`x < k[i]`, and the deviate is `x * w[i]`; otherwise it is accepted if a uniform point between the
densities `f[i]` and `f[i - 1]` lies below the density at `x * w[i]`. Layer `0` is the base, whose
part beyond `r` is the tail. The doubles are given by their bits. -/
structure IntTables where
  /-- The bounds of immediate acceptance. -/
  k : Array UInt64
  /-- The widths of the layers, scaled by the range of the integers. As bits. -/
  wBits : Array UInt64
  /-- The densities at the bounds of the layers. As bits. -/
  fBits : Array UInt64
  /-- The start of the tail. -/
  r : Float
  /-- The inverse of the start of the tail. -/
  invR : Float

/-- The widths of the layers. -/
@[inline] def IntTables.w (t : IntTables) (i : Nat) : Float := Float.ofBits t.wBits[i]!

/-- The densities at the bounds of the layers. -/
@[inline] def IntTables.f (t : IntTables) (i : Nat) : Float := Float.ofBits t.fBits[i]!

section
variable (t : IntTables) (word : σ → UInt64 × σ) (unif : σ → Float × σ)

/-- A standard normal deviate with integer tables `t`, where `split` gives the layer, whether the
deviate is negative, and the integer part of a word from `word`, and `unif` gives uniform doubles in
`[0, 1)` for the slow cases. The tail is Marsaglia's: `x = -log(1 - u) / r` and `y = -log(1 - v)`
until `2y > x²`, with the sign of bit `8` of the integer part. -/
def intNormal (split : UInt64 → Nat × Bool × UInt64) (s : σ) : Float × σ :=
  let (r, s) := word s
  let (idx, neg, rabs) := split r
  let x := rabs.toFloat * t.w idx * (if neg then -1.0 else 1.0)
  if rabs < t.k[idx]! then (x, s)
  else if idx = 0 then tail (rabs >>> 8 &&& 1 = 1) s
  else
    let (u, s) := unif s
    let f := t.f idx
    if (t.f (idx - 1) - f) * u + f < Float.exp (-0.5 * x * x) then (x, s)
    else intNormal split s
partial_fixpoint
where
  /-- The tail beyond `t.r`, negative if `neg`. -/
  tail (neg : Bool) (s : σ) : Float × σ :=
    let (u, s) := unif s
    let xx := -t.invR * Float.log1p (-u)
    let (v, s) := unif s
    let yy := -Float.log1p (-v)
    if yy + yy > xx * xx then (if neg then -(t.r + xx) else t.r + xx, s)
    else tail neg s
  partial_fixpoint

/-- A standard exponential deviate with integer tables `t`, where `split` gives the layer and the
integer part of a word from `word`, and `unif` gives uniform doubles in `[0, 1)` for the slow cases.
The tail is `r - log(1 - u)`. -/
def intExponential (split : UInt64 → Nat × UInt64) (s : σ) : Float × σ :=
  let (r, s) := word s
  let (idx, ri) := split r
  let x := ri.toFloat * t.w idx
  if ri < t.k[idx]! then (x, s)
  else if idx = 0 then
    let (u, s) := unif s
    (t.r - Float.log1p (-u), s)
  else
    let (u, s) := unif s
    let f := t.f idx
    if (t.f (idx - 1) - f) * u + f < Float.exp (-x) then (x, s)
    else intExponential split s
partial_fixpoint

end

/-- Ziggurat tables with double bounds: for each layer `i`, a deviate `x = u * x[i]` is accepted at
once if `|x| < x[i + 1]`; otherwise it is accepted if a uniform point between the densities
`f[i + 1]` and `f[i]` lies below the density at `x`. Layer `0` holds the tail beyond `r`. The
doubles are given by their bits. -/
structure FloatTables where
  /-- The right ends of the layers. As bits. -/
  xBits : Array UInt64
  /-- The densities at the right ends of the layers. As bits. -/
  fBits : Array UInt64
  /-- The start of the tail. -/
  r : Float

/-- The right ends of the layers. -/
@[inline] def FloatTables.x (t : FloatTables) (i : Nat) : Float := Float.ofBits t.xBits[i]!

/-- The densities at the right ends of the layers. -/
@[inline] def FloatTables.f (t : FloatTables) (i : Nat) : Float := Float.ofBits t.fBits[i]!

/-- A deviate by the ziggurat method with double tables `t`, as Rust's `rand_distr`: the layer is
the low 8 bits of a word from `word` and `u` its high 52 bits as a double in `(-1, 1)` if
`symmetric` and in `(0, 1)` otherwise. The slow cases use `unif`, the density `pdf`, and `zeroCase`
for the base layer, which is given `u`. -/
def floatZiggurat (t : FloatTables) (word : σ → UInt64 × σ) (unif : σ → Float × σ)
    (symmetric : Bool) (pdf : Float → Float) (zeroCase : σ → Float → Float × σ) (s : σ) :
    Float × σ :=
  let (bits, s) := word s
  let i := (bits &&& 0xff).toNat
  let f := bits >>> 12
  let u := if symmetric then Float.ofBits ((0x4000000000000000 : UInt64) ||| f) - 3.0
    else Float.ofBits ((0x3ff0000000000000 : UInt64) ||| f) - (1.0 - 1.1102230246251565e-16)
  let x := u * t.x i
  if (if symmetric then x.abs else x) < t.x (i + 1) then (x, s)
  else if i = 0 then zeroCase s u
  else
    let (v, s) := unif s
    if t.f (i + 1) + (t.f i - t.f (i + 1)) * v < pdf x then (x, s)
    else floatZiggurat t word unif symmetric pdf zeroCase s
partial_fixpoint

/-- The normal tail beyond `r` of `rand_distr`, on the side of the sign of `u`: draw `x` and `y`
from `open01`, a source of doubles in `(0, 1)`, as `log x / r` and `log y` until `-2y ≥ x²`, and
give `r - x`. -/
def normalTail (r : Float) (open01 : σ → Float × σ) (s : σ) (u : Float) : Float × σ :=
  let (x, s) := loop 1.0 0.0 s
  (if u < 0.0 then x - r else r - x, s)
where
  /-- Draw `x` and `y` until `-2y ≥ x²`. -/
  loop (x y : Float) (s : σ) : Float × σ :=
    if -2.0 * y < x * x then
      let (x', s) := open01 s
      let (y', s) := open01 s
      loop (Float.log x' / r) (Float.log y') s
    else (x, s)
  partial_fixpoint

end Random.Ziggurat
