/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Rust.RngExt
public import Random.Rust.Ziggurat

public section

/-! # Normal and exponential distributions of Rust's `rand_distr`

`standardNormal`, `normal`, `exp1` and `exp` reproduce `StandardNormal`, `Normal`, `Exp1` and `Exp`
of Rust's `rand_distr` for `f64`, on any generator of `Random.Rust.Rng`: from the same generator,
they give the same values as Rust. They use the ziggurat method of Marsaglia and Tsang with the
tables of `rand_distr`, which call `exp` and `ln` in their slow cases, as Rust does, so they agree
with Rust when both run on the same platform.

This follows `rand_distr` 0.6.

Sample usage:
```
import Random.Rust.Distr
import Random.Rust.Xoshiro

open Random.Rust

#eval (Rng.standardNormal (SmallRng.seedFromU64 42)).1 -- 0.834398
```
-/

namespace Random.Rust.Rng
variable [Rng σ]

/-- `ziggurat`: draw `i` and `u` from a 64-bit word, accept `x = u * xTab[i]` when below the next
layer, call `zeroCase u` on the base layer, and otherwise accept `x` with the probability given by
`pdf`. -/
@[specialize] def ziggurat (s : σ) (symmetric : Bool) (xTab fTab : Array Float)
    (pdf : Float → Float) (zeroCase : σ → Float → Float × σ) : Float × σ :=
  let (bits, s) := nextU64 s
  let i := (bits &&& 0xff).toNat
  let f := bits >>> 12
  let u := if symmetric then Float.ofBits ((0x4000000000000000 : UInt64) ||| f) - 3.0
    else Float.ofBits ((0x3ff0000000000000 : UInt64) ||| f) - (1.0 - 1.1102230246251565e-16)
  let x := u * xTab[i]!
  if (if symmetric then x.abs else x) < xTab[i + 1]! then (x, s)
  else if i = 0 then zeroCase s u
  else
    let (v, s) := randomF64 s
    if fTab[i + 1]! + (fTab[i]! - fTab[i + 1]!) * v < pdf x then (x, s)
    else ziggurat s symmetric xTab fTab pdf zeroCase
partial_fixpoint

/-- `sample(StandardNormal)`: a standard normal deviate. -/
def standardNormal (s : σ) : Float × σ :=
  ziggurat s true Ziggurat.normX Ziggurat.normF (fun x => Float.exp (-x * x / 2.0)) tail
where
  /-- The tail beyond `Ziggurat.normR`, on the side of `u`. -/
  tail (s : σ) (u : Float) : Float × σ :=
    let (x, s) := loop 1.0 0.0 s
    (if u < 0.0 then x - Ziggurat.normR else Ziggurat.normR - x, s)
  /-- Draw `x` and `y` until `-2y ≥ x²`. -/
  loop (x y : Float) (s : σ) : Float × σ :=
    if -2.0 * y < x * x then
      let (x', s) := randomOpen01 s
      let (y', s) := randomOpen01 s
      loop (Float.log x' / Ziggurat.normR) (Float.log y') s
    else (x, s)
  partial_fixpoint

/-- `Normal::new(mean, std_dev).sample()`: `mean + std_dev * z` for a standard normal `z`. -/
def normal (s : σ) (mean stdDev : Float) : Float × σ :=
  let (z, s) := standardNormal s
  (mean + stdDev * z, s)

/-- `sample(Exp1)`: a standard exponential deviate. -/
def exp1 (s : σ) : Float × σ :=
  ziggurat s false Ziggurat.expX Ziggurat.expF (fun x => Float.exp (-x)) fun s _ =>
    let (v, s) := randomF64 s
    (Ziggurat.expR - Float.log v, s)

/-- `Exp::new(lambda).sample()`: `e * (1 / lambda)` for a standard exponential `e`. -/
def exp (s : σ) (lambda : Float) : Float × σ :=
  let (e, s) := exp1 s
  (e * (1.0 / lambda), s)

end Random.Rust.Rng
