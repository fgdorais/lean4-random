/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Compat.Rust.RngExt
public import Random.Distribution.Ziggurat.Rust

public section

/-! # Normal and exponential distributions of Rust's `rand_distr`

`standardNormal`, `normal`, `exp1` and `exp` reproduce `StandardNormal`, `Normal`, `Exp1` and `Exp`
of Rust's `rand_distr` for `f64`, on any generator of `Random.Rust.Rng`: from the same generator,
they give the same values as Rust. They use `Ziggurat.floatZiggurat`, the double form of the
ziggurat method, with the tables of `rand_distr`; its slow cases call `exp` and `ln`, as Rust does,
so they agree with Rust when both run on the same platform.

This follows `rand_distr` 0.6.

Sample usage:
```
import Random.Compat.Rust.Distr
import Random.Compat.Rust.Generators

open Random.Rust

#eval (Rng.standardNormal (SmallRng.seedFromU64 42)).1 -- 0.834398
```
-/

namespace Random.Rust.Rng
variable [Rng σ]

/-- `sample(StandardNormal)`: a standard normal deviate. -/
def standardNormal (s : σ) : Float × σ :=
  Ziggurat.floatZiggurat Ziggurat.rustNormal nextU64 randomF64 true
    (fun x => Float.exp (-x * x / 2.0)) (Ziggurat.normalTail Ziggurat.rustNormal.r randomOpen01) s

/-- `Normal::new(mean, std_dev).sample()`: `mean + std_dev * z` for a standard normal `z`. -/
def normal (s : σ) (mean stdDev : Float) : Float × σ :=
  let (z, s) := standardNormal s
  (mean + stdDev * z, s)

/-- `sample(Exp1)`: a standard exponential deviate. -/
def exp1 (s : σ) : Float × σ :=
  Ziggurat.floatZiggurat Ziggurat.rustExponential nextU64 randomF64 false (fun x => Float.exp (-x))
    (fun s _ => let (v, s) := randomF64 s; (Ziggurat.rustExponential.r - Float.log v, s)) s

/-- `Exp::new(lambda).sample()`: `e * (1 / lambda)` for a standard exponential `e`. -/
def exp (s : σ) (lambda : Float) : Float × σ :=
  let (e, s) := exp1 s
  (e * (1.0 / lambda), s)

end Random.Rust.Rng
