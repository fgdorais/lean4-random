/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.SubtractWithCarry

public section

/-! # Discard block adaptor

Generic implementation of the discard block engine adaptor, following `std::discard_block_engine`
from C++ [rand.adapt.disc]: from each block of `p` outputs of a base engine, only the first `r`
are used and the rest are discarded. Any `Random.Engine` can be used as base engine.

The configurations `ranlux24` and `ranlux48` with the base engines `ranlux24_base` and
`ranlux48_base` from `Random.Engine.SubtractWithCarry` agree with `std::ranlux24` and `std::ranlux48`,
the RANLUX generators of Lüscher (1994) and James (1994) at luxury levels 3 and 2.

Use `cfg.ofEngine e` to adapt an engine state `e`. For example `ranlux24.ofEngine
(ranlux24_base.init seed)` creates a RANLUX24 generator; `ranlux24.init seed` is a shortcut.

Sample usage:
```
import Random.Engine.DiscardBlock

open Random.DiscardBlock

#eval (ranlux24.init.update 9999).next.1 -- 0x97160a#24
```

### References:

- Lüscher, Martin (1994),
  [**A portable high-quality random number generator for lattice field theory simulations**](https://doi.org/10.1016/0010-4655(94)90232-1),
  Comput. Phys. Commun. 79, No. 1, 100-110.

- James, F. (1994),
  [**RANLUX: A Fortran implementation of the high-quality pseudorandom number generator of
  Lüscher**](https://doi.org/10.1016/0010-4655(94)90233-X),
  Comput. Phys. Commun. 79, No. 1, 111-114.

- ISO/IEC 14882:2026, Programming languages — C++, [rand.adapt.disc].
-/

namespace Random.DiscardBlock

/--
Discard block configuration.

Letters in parentheses correspond to the names used in the C++ standard [rand.adapt.disc].
-/
structure Config where
  /-- Block size (`p`). -/
  blockSize : Nat
  /-- Number of outputs used from each block (`r`). -/
  usedSize : Nat
  /-- At least one output of each block is used. -/
  zero_lt_usedSize : 0 < usedSize
  /-- The number of outputs used is at most the block size. -/
  usedSize_le_blockSize : usedSize ≤ blockSize

/-- Discard block state with base engine states `σ`. -/
structure State (cfg : Config) (σ : Type u) where
  /-- Base engine state. -/
  base : σ
  /-- Number of outputs already used from the current block (`n`). -/
  count : Nat

/-- Adapt a base engine state; its next output starts a block. -/
@[expose] def Config.ofEngine (cfg : Config) (e : σ) : State cfg σ := ⟨e, 0⟩

instance [Inhabited σ] : Inhabited (State cfg σ) := ⟨cfg.ofEngine default⟩

namespace State
variable [Engine σ α]

/-- Discard block iteration: once `r` outputs of a block are used, the other `p - r` are
discarded. -/
@[expose, specialize] protected def next (s : State cfg σ) : α × State cfg σ :=
  let (e, n) := if s.count < cfg.usedSize then (s.base, s.count)
    else (Engine.discard s.base (cfg.blockSize - cfg.usedSize), 0)
  let (y, e) := Engine.next e
  (y, ⟨e, n + 1⟩)

/-- Update the state by a number of generation steps (default 1). -/
@[expose] protected def update (s : State cfg σ) : (steps : Nat := 1) → State cfg σ
  | 0 => s
  | steps+1 => s.next.2.update steps

instance : Std.Stream (State cfg σ) α where
  next? s := s.next

instance : Engine (State cfg σ) α where
  next := State.next
  toNat := Engine.toNat σ
  min := Engine.min σ
  max := Engine.max σ

/-- A map of base engines induces a map of discard block engines. -/
@[expose] def map [Engine τ β] (f : Engine.Hom σ τ) :
    Engine.Hom (State cfg σ) (State cfg τ) where
  state s := ⟨f.state s.base, s.count⟩
  output := f.output
  next_state s := by
    simp only [Engine.next, State.next]
    split <;> simp [f.discard_state, f.next_state]

theorem map_ofEngine [Engine τ β] (f : Engine.Hom σ τ) (e : σ) :
    (map (cfg := cfg) f).state (cfg.ofEngine e) = cfg.ofEngine (f.state e) := rfl

end State

/-- Configuration of `std::ranlux24`: use `23` of each block of `223` outputs of
`ranlux24_base`. -/
@[expose, reducible] def ranlux24 : Config where
  blockSize := 223
  usedSize := 23
  zero_lt_usedSize := by decide
  usedSize_le_blockSize := by decide

/-- Configuration of `std::ranlux48`: use `11` of each block of `389` outputs of
`ranlux48_base`. -/
@[expose, reducible] def ranlux48 : Config where
  blockSize := 389
  usedSize := 11
  zero_lt_usedSize := by decide
  usedSize_le_blockSize := by decide

open SubtractWithCarry in
/-- RANLUX24 initialization given an optional seed, as for `std::ranlux24`. -/
@[expose] def ranlux24.init (seed : Nat := 0) :
    State ranlux24 (SubtractWithCarry.State ranlux24_base) :=
  ranlux24.ofEngine (ranlux24_base.init seed)

open SubtractWithCarry in
/-- RANLUX48 initialization given an optional seed, as for `std::ranlux48`. -/
@[expose] def ranlux48.init (seed : Nat := 0) :
    State ranlux48 (SubtractWithCarry.State ranlux48_base) :=
  ranlux48.ofEngine (ranlux48_base.init seed)

end Random.DiscardBlock
