/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.LinearCongruential

public section

/-! # Shuffle order adaptor

Generic implementation of the shuffle order engine adaptor, following `std::shuffle_order_engine`
from C++ [rand.adapt.shuf]: the outputs of a base engine go through a table of `k` values, and each
output picks the table entry to deliver next, as in Algorithm B of Knuth (1997, §3.2.2), after
Bays and Durham (1976). Any `Random.Engine` can be used as base engine.

The configuration `knuth_b` with the base engine `minstd_rand0` from
`Random.Engine.LinearCongruential` agrees with `std::knuth_b`.

Use `cfg.ofEngine e` to adapt an engine state `e`; this fills the table and the first value with
the first `k + 1` outputs of `e`. For example `knuth_b.ofEngine (minstd_rand0.init seed)` creates a
Knuth B generator; `knuth_b.init seed` is a shortcut.

Sample usage:
```
import Random.Engine.ShuffleOrder

open Random.ShuffleOrder

#eval (knuth_b.init.update 9999).next.1 -- 0x424cf248#32
```

### References:

- Bays, Carter and Durham, S. D. (1976),
  [**Improving a poor random number generator**](https://doi.org/10.1145/355666.355670),
  ACM Trans. Math. Softw. 2, No. 1, 59-64.

- Knuth, Donald E. (1997), **The art of computer programming. Vol. 2: Seminumerical algorithms**,
  3rd ed., Addison-Wesley.

- ISO/IEC 14882:2026, Programming languages — C++, [rand.adapt.shuf].
-/

namespace Random.ShuffleOrder

/--
Shuffle order configuration.

Letters in parentheses correspond to the names used in the C++ standard [rand.adapt.shuf].
-/
structure Config where
  /-- Table size (`k`). -/
  tableSize : Nat
  /-- The table is not empty. -/
  zero_lt_tableSize : 0 < tableSize

/-- Shuffle order state with base engine states `σ`, whose outputs are `α`. -/
structure State (cfg : Config) (σ : Type u) {α : Type v} [Engine σ α] where
  /-- Base engine state. -/
  base : σ
  /-- Table of values (`V`). -/
  table : Vector α cfg.tableSize
  /-- Last value (`Y`). -/
  last : α

namespace Config
variable [Engine σ α]

/-- Adapt a base engine state: its next `k` outputs fill the table, and the following one is the
first value. -/
@[expose, specialize] def ofEngine (cfg : Config) (e : σ) : State cfg σ :=
  let (table, e) := loop e (.emptyWithCapacity cfg.tableSize)
  let (y, e) := Engine.next e
  ⟨e, table, y⟩
where
  /-- Fill the rest of the table. -/
  loop (e : σ) (v : Array α) : Vector α cfg.tableSize × σ :=
    if _ : v.size < cfg.tableSize then
      let (y, e) := Engine.next e
      loop e (v.push y)
    else (⟨v.extract 0 cfg.tableSize, by simp; lia⟩, e)
  termination_by cfg.tableSize - v.size

end Config

instance [Engine σ α] [Inhabited σ] : Inhabited (State cfg σ) := ⟨cfg.ofEngine default⟩

namespace State
variable [Engine σ α]

/-- Table index selected by a value `y`: `⌊k * (y - min) / (max - min + 1)⌋`. -/
@[expose] def index (cfg : Config) (σ : Type u) [Engine σ α] (y : α) : Fin cfg.tableSize :=
  ⟨min (cfg.tableSize * (Engine.toNat σ y - Engine.toNat σ (Engine.min σ)) / Engine.range σ)
    (cfg.tableSize - 1), by have := cfg.zero_lt_tableSize; lia⟩

/-- Shuffle order iteration: the last value selects a table entry, which is the output and the
next last value; the entry is replaced by the next output of the base engine. -/
@[expose, specialize] protected def next (s : State cfg σ) : α × State cfg σ :=
  let j := index cfg σ s.last
  let y := s.table[j]
  let (x, e) := Engine.next s.base
  (y, ⟨e, s.table.set j x, y⟩)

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

/-- A map of base engines that preserves the natural number values of outputs, the smallest output
and the largest output, induces a map of shuffle order engines. -/
@[expose] def map [Engine τ β] (f : Engine.Hom σ τ)
    (toNat_output : ∀ x, Engine.toNat τ (f.output x) = Engine.toNat σ x)
    (output_min : f.output (Engine.min σ) = Engine.min τ)
    (output_max : f.output (Engine.max σ) = Engine.max τ) :
    Engine.Hom (State cfg σ) (State cfg τ) where
  state s := ⟨f.state s.base, s.table.map f.output, f.output s.last⟩
  output := f.output
  next_state s := by
    have hi : index cfg τ (f.output s.last) = index cfg σ s.last := by
      simp only [index, Engine.range, toNat_output, ← output_min, ← output_max]
    simp only [Engine.next, State.next, hi, f.next_state, Fin.getElem_fin, Vector.getElem_map,
      Vector.map_set]

private theorem map_ofEngine_loop [Engine τ β] (f : Engine.Hom σ τ) (e : σ) (v : Array α) :
    Config.ofEngine.loop cfg (f.state e) (v.map f.output) =
      ((Config.ofEngine.loop cfg e v).1.map f.output,
        f.state (Config.ofEngine.loop cfg e v).2) := by
  fun_induction Config.ofEngine.loop cfg e v with
  | case1 e v h y e' hn ih =>
    rw [Config.ofEngine.loop.eq_def]
    simp only [Array.size_map, h, dite_true, f.next_state, hn]
    rw [← ih, Array.map_push]
  | case2 e v h =>
    rw [Config.ofEngine.loop.eq_def]
    simp only [Array.size_map, h, dite_false]
    simp [Vector.map, Array.map_extract]

theorem map_ofEngine [Engine τ β] (f : Engine.Hom σ τ) toNat_output output_min output_max
    (e : σ) : (map (cfg := cfg) f toNat_output output_min output_max).state (cfg.ofEngine e) =
      cfg.ofEngine (f.state e) := by
  simp only [map, Config.ofEngine]
  have := map_ofEngine_loop (cfg := cfg) f e #[]
  simp only [Array.map_empty] at this
  simp only [Array.emptyWithCapacity, this, f.next_state]

end State

/-- Configuration of `std::knuth_b`: a table of `256` values, with base engine `minstd_rand0`. -/
@[expose, reducible] def knuth_b : Config where
  tableSize := 256
  zero_lt_tableSize := by decide

open LinearCongruential in
/-- Knuth B initialization given an optional seed, as for `std::knuth_b`. -/
@[expose] def knuth_b.init (seed : Nat := 1) :
    State knuth_b (LinearCongruential.State minstd_rand0) :=
  knuth_b.ofEngine (minstd_rand0.init seed)

end Random.ShuffleOrder
