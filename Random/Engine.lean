/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public section

/-! # Random number engines

The class `Random.Engine σ α` is for pseudorandom number engine states `σ` producing outputs of
type `α` in a known range, after the C++ uniform random bit generator requirements
[rand.req.urng]. It is what the engine adaptors `DiscardBlock`, `ShuffleOrder` and
`IndependentBits` need from their base engines.
-/

namespace Random

/-- Pseudorandom number engine with states `σ` and outputs of type `α`. All outputs `x` satisfy
`toNat σ (min σ) ≤ toNat σ x ≤ toNat σ (max σ)`; the bound is not enforced. -/
class Engine (σ : Type u) (α : outParam (Type v)) where
  /-- Produce the next output and the new state. -/
  next : σ → α × σ
  /-- Natural number value of an output. -/
  toNat : α → Nat
  /-- Smallest possible output. -/
  min : α
  /-- Largest possible output. -/
  max : α

namespace Engine
variable [Engine σ α]

/-- Advance the state by a number of generation steps, discarding the outputs. -/
@[expose, specialize] def discard (s : σ) : Nat → σ
  | 0 => s
  | n+1 => discard (next s).2 n

@[simp] theorem discard_zero (s : σ) : discard s 0 = s := rfl

theorem discard_succ (s : σ) (n : Nat) : discard s (n+1) = discard (next s).2 n := rfl

/-- Number of possible outputs, `toNat max - toNat min + 1`. -/
@[expose] def range (σ : Type u) {α : outParam (Type v)} [Engine σ α] : Nat :=
  toNat σ (max σ) - toNat σ (min σ) + 1

end Engine

/-- Maps between engines that commute with `next`, along with a map of outputs. Fast
implementations of engines are related to generic specifications by such maps. -/
structure Engine.Hom (σ : Type u) (τ : Type u') [Engine σ α] [Engine τ β] where
  /-- Map of states. -/
  state : σ → τ
  /-- Map of outputs. -/
  output : α → β
  /-- The map of states commutes with `next`. -/
  next_state (s : σ) : next (state s) = (output (next s).1, state (next s).2)

namespace Engine.Hom
variable {σ : Type u} {τ : Type u'} [Engine σ α] [Engine τ β]

theorem discard_state (f : Engine.Hom σ τ) (s : σ) (n : Nat) :
    discard (f.state s) n = f.state (discard s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [discard_succ, f.next_state, ih]

end Engine.Hom

end Random
