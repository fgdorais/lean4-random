/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Init

public section

/-! # Normal deviates

The methods that libraries use for standard normal deviates from uniform doubles in `[0, 1)`, given
by `unif : σ → Float × σ`, other than the ziggurat method of `Random.Distribution.Ziggurat`:

- `polar`: Marsaglia's polar method, a pair of deviates from each accepted pair of uniform doubles,
  as Java's `nextGaussian`, libstdc++'s `normal_distribution` and NumPy's legacy `RandomState`.
  Which of the two comes first is the caller's choice.
- `boxMuller`: the Box–Muller method, a pair of deviates from each pair of uniform doubles, as
  Python's `gauss`.
- `ratioOfUniforms`: the ratio of uniforms method of Kinderman and Monahan, as Python's
  `normalvariate`.
- `quantile`: the normal quantile function by Wichura's algorithm AS 241, for inversion, as R.

### References:

- Marsaglia, George and Bray, Thomas A. (1964), [**A convenient method for generating normal
  variables**](https://doi.org/10.1137/1006063), SIAM Rev. 6, No. 3, 260-264.

- Box, George E. P. and Muller, Mervin E. (1958), [**A note on the generation of random normal
  deviates**](https://doi.org/10.1214/aoms/1177706645), Ann. Math. Stat. 29, No. 2, 610-611.

- Kinderman, Albert J. and Monahan, John F. (1977), [**Computer generation of random variables
  using the ratio of uniform deviates**](https://doi.org/10.1145/355744.355750), ACM Trans. Math.
  Softw. 3, No. 3, 257-260.

- Wichura, Michael J. (1988), [**Algorithm AS 241: The percentage points of the normal
  distribution**](https://doi.org/10.2307/2347330), J. R. Stat. Soc. C 37, No. 3, 477-484.
-/

namespace Random.Normal

/-- Marsaglia's polar method: draw `u` and `v` until `r = x² + y²` is in `(0, 1)`, for `x = 2u - 1`
and `y = 2v - 1`, or in `(0, 1]` if `closed`, as libstdc++; then the deviates are `x * m` and
`y * m` for `m = √(-2 log r / r)`, computed with the logarithm `log`, which is `Float.log` unless
the library uses its own, as Java. -/
def polar (unif : σ → Float × σ) (log : Float → Float := Float.log) (closed : Bool := false)
    (s : σ) : (Float × Float) × σ :=
  let (u, s) := unif s
  let (v, s) := unif s
  let x := 2.0 * u - 1.0
  let y := 2.0 * v - 1.0
  let r := x * x + y * y
  if (if closed then r > 1.0 else r ≥ 1.0) || r == 0.0 then polar unif log closed s else
  let m := Float.sqrt (-2.0 * log r / r)
  ((x * m, y * m), s)
partial_fixpoint

/-- `π` as a double. -/
private def pi : Float := 3.141592653589793

/-- The Box–Muller method: `cos(2πu) * g` and `sin(2πu) * g` for `g = √(-2 log(1 - v))`. -/
def boxMuller (unif : σ → Float × σ) (s : σ) : (Float × Float) × σ :=
  let (u, s) := unif s
  let (v, s) := unif s
  let x2pi := u * (2.0 * pi)
  let g2rad := Float.sqrt (-2.0 * Float.log (1.0 - v))
  ((Float.cos x2pi * g2rad, Float.sin x2pi * g2rad), s)

/-- The ratio of uniforms method of Kinderman and Monahan: `z = c (u - 1/2) / v` for
`c = 4 e^(-1/2) / √2`, with `u` and `1 - v` uniform, until `z² / 4 ≤ -log v`. -/
def ratioOfUniforms (unif : σ → Float × σ) (s : σ) : Float × σ :=
  loop (4.0 * Float.exp (-0.5) / Float.sqrt 2.0) s
where
  /-- Draw until accepted. -/
  loop (c : Float) (s : σ) : Float × σ :=
    let (u1, s) := unif s
    let (u2, s) := unif s
    let u2 := 1.0 - u2
    let z := c * (u1 - 0.5) / u2
    if z * z / 4.0 ≤ -Float.log u2 then (z, s) else loop c s
  partial_fixpoint

/-- The quantile function of the standard normal distribution, by Wichura's algorithm AS 241, for
`0 < p < 1`, as R's `qnorm`; it is `-∞` for `p ≤ 0` and `∞` for `p ≥ 1`. R uses other formulas when
`min p (1 - p) < exp (-729)`, which inversion from doubles never needs; here they are cut off at
`-∞` and `∞`. -/
def quantile (p : Float) : Float :=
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

end Random.Normal
