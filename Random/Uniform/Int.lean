/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine

public section

/-! # Uniform integers in a range

The algorithms that turn uniform words into a uniform integer below a bound `n`, each as libraries
use them, so that a language's choice is one of these with its own word source. The word sources
are functions `next : σ → Nat × σ` that give uniform numbers below `2 ^ w`, or below an engine's
range for `division` and `combine`.

- `lemire`: Lemire's multiply-and-reject method, as libstdc++'s `uniform_int_distribution`, Rust's
  `Uniform`, Julia's ranges and NumPy's `Generator.integers`. Lemire's "nearly divisionless"
  variants compute the threshold only when needed, which doesn't change the result.
- `rejection`: draw `k` bits until they are below `n`, as Python's `randrange` (with
  `k = n.log2 + 1`), NumPy's masked method and legacy `RandomState`, R's `sample` and Julia's
  128-bit ranges (with `k = (n - 1).log2 + 1`).
- `modulo`: reduce a word modulo `n`, rejecting the incomplete last interval, as Java's
  `nextInt(bound)`.
- `canon`: Canon's multiply-and-correct method, which never rejects, as Rust's `random_range`.
- `division`: divide by `⌊r / n⌋`, rejecting the incomplete last interval, for engines whose range
  `r` is not a power of two, as libstdc++.
- `combine`: combine several draws for bounds beyond an engine's range, as libstdc++.

### References:

- Lemire, Daniel (2019), [**Fast random integer generation in an interval**](
  https://doi.org/10.1145/3230636), ACM Trans. Model. Comput. Simul. 29, No. 1, 1-12.

- Canon, Stephen (2020), the method described in [**Efficiently generating a number in a range**](
  https://github.com/apple/swift/pull/39143) and used by Rust's `rand` 0.9 and later.
-/

namespace Random.Uniform

/-- Lemire's method: a number below `n`, for `0 < n ≤ 2 ^ w`, with words below `2 ^ w`: the high
part of `x * n`, drawing `x` again while the low part is below `(2 ^ w - n) % n`. -/
def lemire (next : σ → Nat × σ) (w n : Nat) (s : σ) : Nat × σ :=
  loop ((2 ^ w - n) % n) s
where
  /-- Draw until the low part is at least the threshold `t`. -/
  loop (t : Nat) (s : σ) : Nat × σ :=
    let (x, s) := next s
    if x * n % 2 ^ w ≥ t then (x * n / 2 ^ w, s) else loop t s
  partial_fixpoint

/-- Rejection: draw `k` bits with `bits k` until they are below `n`. Any `k` with `n ≤ 2 ^ k`
works; Python takes `k = n.log2 + 1` and most others the smallest, `k = (n - 1).log2 + 1`. -/
def rejection (bits : Nat → σ → Nat × σ) (k n : Nat) (s : σ) : Nat × σ :=
  let (x, s) := bits k s
  if x < n then (x, s) else rejection bits k n s
partial_fixpoint

/-- The modulo method: `x % n` for a word `x` below `2 ^ w`, drawing `x` again while it lies in the
incomplete last interval, that is `2 ^ w < x - x % n + n`. -/
def modulo (next : σ → Nat × σ) (w n : Nat) (s : σ) : Nat × σ :=
  let (x, s) := next s
  if x - x % n + n ≤ 2 ^ w then (x % n, s) else modulo next w n s
partial_fixpoint

/-- Canon's method: a number below `n`, for `0 < n < 2 ^ w`, with words below `2 ^ w`: the high
part of `x * n`, plus the carry of the high part of `y * n` into the low part of `x * n`, drawing
`y` only when that low part is above `2 ^ w - n`. -/
def canon (next : σ → Nat × σ) (w n : Nat) (s : σ) : Nat × σ :=
  let (x, s) := next s
  let p := x * n
  let lo := p % 2 ^ w
  if lo > 2 ^ w - n then
    let (y, s) := next s
    let carry := if lo + y * n / 2 ^ w ≥ 2 ^ w then 1 else 0
    (p / 2 ^ w + carry, s)
  else (p / 2 ^ w, s)

/-- Division: a number below `n`, for `0 < n ≤ r`, with draws `x` below `r` or more: `x / ⌊r / n⌋`,
drawing `x` again while `x ≥ n * ⌊r / n⌋`. Libstdc++ takes `r` one less than the number of values
of the engine, which gives other results when `n` divides that number. -/
def division (next : σ → Nat × σ) (r n : Nat) (s : σ) : Nat × σ :=
  let scaling := r / n
  loop scaling (n * scaling) s
where
  /-- Draw until below `past`. -/
  loop (scaling past : Nat) (s : σ) : Nat × σ :=
    let (x, s) := next s
    if x ≥ past then loop scaling past s else (x / scaling, s)
  partial_fixpoint

/-- Combining draws, for a number at most `m` with draws below `r ≤ m`, computed in words of
`width` bits: `r * h + x` for a high part `h` from `high`, which gives a number at most `m / r`,
and a draw `x`, drawing again on overflow or when above `m`. -/
def combine (high : σ → Nat × σ) (next : σ → Nat × σ) (r m width : Nat) (s : σ) : Nat × σ :=
  let (h, s) := high s
  let tmp := r * h % 2 ^ width
  let (x, s) := next s
  let ret := (tmp + x) % 2 ^ width
  if ret > m || ret < tmp then combine high next r m width s else (ret, s)
partial_fixpoint

end Random.Uniform
