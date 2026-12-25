/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine

public section

/-! # Independent bits adaptor

Generic implementation of the independent bits engine adaptor, following
`std::independent_bits_engine` from C++ [rand.adapt.ibits]: outputs of `w` bits are made from the
low bits of several outputs of a base engine, rejecting the outputs that would make the result
biased. Any `Random.Engine` can be used as base engine; outputs are `BitVec w`.

Use `ofEngine w e` to adapt an engine state `e`.

Sample usage:
```
import Random.Engine.IndependentBits
import Random.Engine.LinearCongruential

open Random LinearCongruential

-- 64-bit outputs from `minstd_rand`, as for
-- `std::independent_bits_engine<std::minstd_rand, 64, std::uint64_t>`
#eval (IndependentBits.ofEngine 64 minstd_rand.init).next.1 -- 0x05e47095f8791f45#64
```

### References:

- ISO/IEC 14882:2026, Programming languages — C++, [rand.adapt.ibits].
-/

namespace Random.IndependentBits

/-- Independent bits state, with outputs of `w` bits and base engine states `σ`. -/
structure State (w : Nat) (σ : Type u) where
  /-- Base engine state. -/
  base : σ

/-- Adapt a base engine state to produce outputs of `w` bits. -/
@[expose] def ofEngine (w : Nat) (e : σ) : State w σ := ⟨e⟩

/-- The parameters of the C++ standard [rand.adapt.ibits]: from `m = ⌊log₂ R⌋` where `R` is the
range of the base engine, `n` base outputs are used, `n₀` of them with `w₀` bits below `y₀` and
the rest with `w₀ + 1` bits below `y₁`. -/
structure Params where
  /-- Number of base outputs per output (`n`). -/
  n : Nat
  /-- Number of base outputs with `w₀` bits (`n₀`). -/
  n₀ : Nat
  /-- Number of bits used from the first `n₀` base outputs (`w₀`). -/
  w₀ : Nat
  /-- Bound for the first `n₀` base outputs, after subtracting the minimum (`y₀`). -/
  y₀ : Nat
  /-- Bound for the other base outputs, after subtracting the minimum (`y₁`). -/
  y₁ : Nat

/-- The parameters for outputs of `w` bits from a base engine with range `R`. -/
@[expose] def params (w R : Nat) : Params :=
  let m := R.log2
  let n := (w + m - 1) / m
  let p := ofCount n
  if R - p.y₀ ≤ p.y₀ / n then p else ofCount (n + 1)
where
  /-- The parameters given `n`. -/
  ofCount (n : Nat) : Params :=
    let w₀ := w / n
    { n, n₀ := n - w % n, w₀, y₀ := 2 ^ w₀ * (R / 2 ^ w₀),
      y₁ := 2 ^ (w₀ + 1) * (R / 2 ^ (w₀ + 1)) }

variable [Engine σ α]

/-- Draw base outputs until one is below `y`, after subtracting the minimum; return it, after
subtracting the minimum. This doesn't terminate if no such outputs come up. -/
@[expose, specialize] def draw (e : σ) (y : Nat) : Nat × σ :=
  let (u, e) := Engine.next e
  let u := Engine.toNat σ u - Engine.toNat σ (Engine.min σ)
  if u < y then (u, e) else draw e y
partial_fixpoint

/-- Independent bits iteration. -/
@[expose, specialize] protected def State.next (s : State w σ) : BitVec w × State w σ :=
  let p := params w (Engine.range σ)
  let (x, e) := loop p p.w₀ p.y₀ p.n₀ 0 s.base
  let (x, e) := loop p (p.w₀ + 1) p.y₁ (p.n - p.n₀) x e
  (.ofNat w x, ⟨e⟩)
where
  /-- Shift in the low `b` bits of `k` base outputs below `y` to `x`. -/
  loop (p : Params) (b y : Nat) : (k : Nat) → (x : Nat) → σ → Nat × σ
    | 0, x, e => (x, e)
    | k+1, x, e =>
      let (u, e) := draw e y
      loop p b y k (x <<< b + u % 2 ^ b) e

/-- Update the state by a number of generation steps (default 1). -/
@[expose] protected def State.update (s : State w σ) : (steps : Nat := 1) → State w σ
  | 0 => s
  | steps+1 => s.next.2.update steps

instance : Std.Stream (State w σ) (BitVec w) where
  next? s := s.next

instance : Engine (State w σ) (BitVec w) where
  next := State.next
  toNat := BitVec.toNat
  min := 0
  max := .allOnes w

end Random.IndependentBits
