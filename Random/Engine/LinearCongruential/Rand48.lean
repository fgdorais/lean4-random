/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.LinearCongruential

public section

/-! # The 48-bit generator of `drand48` and Java on fixed-width words

Implementation of the linear congruential generator `x ↦ (0x5DEECE66D * x + 11) % 2 ^ 48` on
`UInt64` words. `Rand48` produces the same outputs as the generic implementation in
`Random.Engine.LinearCongruential` with the configuration `rand48`, but is much faster since it
avoids `Nat` and `BitVec` arithmetic. Both `Std.Stream` and `Random.Engine` interfaces are
provided, as well as conversions to and from the generic states.

POSIX's `drand48` family and Java's `java.util.Random` both use this generator and read their
outputs from the high bits of the new state; they differ in how they seed it.

The agreement with the generic implementation is proved: `toState` commutes with `init`, `next`
and `update`, and the outputs of `next` agree after `toBitVec`.

Sample usage:
```
import Random.Engine.LinearCongruential.Rand48

open Random.LinearCongruential

#eval Rand48.init.next.1 -- 111594912960769
```
-/

namespace Random.LinearCongruential

/-- State of the 48-bit generator `rand48`. -/
structure Rand48 where
  /-- Current value. -/
  value : UInt64
  /-- The value is less than `2 ^ 48`. -/
  lt : value.toNat < 2 ^ 48

namespace Rand48

private theorem toNat_and_mask (x : UInt64) : (x &&& 0xffffffffffff).toNat = x.toNat % 2 ^ 48 := by
  simp only [UInt64.toNat_and, UInt64.reduceToNat]
  rw [show 281474976710655 = 2 ^ 48 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

/-- Initialization given an optional seed: the state is `seed % 2 ^ 48`. -/
def init (seed : UInt64 := 0x1234ABCD330E) : Rand48 :=
  ⟨seed &&& 0xffffffffffff, by rw [toNat_and_mask]; exact Nat.mod_lt _ (by decide)⟩

/-- Linear congruential iteration: the output is the new state. -/
@[inline] def next (s : Rand48) : UInt64 × Rand48 :=
  let x := (0x5DEECE66D * s.value + 11) &&& 0xffffffffffff
  (x, ⟨x, by simp only [x]; rw [toNat_and_mask]; exact Nat.mod_lt _ (by decide)⟩)

/-- Update the state by a number of generation steps (default 1). -/
def update (s : Rand48) : (steps : Nat := 1) → Rand48
  | 0 => s
  | steps+1 => s.next.2.update steps

instance : Std.Stream Rand48 UInt64 where
  next? s := s.next

instance : Engine Rand48 UInt64 where
  next := next
  toNat := UInt64.toNat
  min := 0
  max := 0xffffffffffff

/-- Convert to a generic `rand48` state. -/
def toState (s : Rand48) : State rand48 := ⟨⟨s.value.toNat, s.lt⟩⟩

/-- Convert from a generic `rand48` state. -/
def ofState (s : State rand48) : Rand48 :=
  ⟨s.value.val.toUInt64, by
    have : s.value.val < 2 ^ 48 := s.value.isLt
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by lia)]
    exact this⟩

@[simp] theorem toState_ofState (s : State rand48) : (ofState s).toState = s := by
  have : s.value.val < 2 ^ 48 := s.value.isLt
  simp only [toState, ofState, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  congr; rw [Nat.mod_eq_of_lt (by lia)]

@[simp] theorem ofState_toState (s : Rand48) : ofState s.toState = s := by
  simp [toState, ofState]

/-! ### Agreement with the generic implementation -/

private theorem toNat_next (s : Rand48) :
    ((0x5DEECE66D * s.value + 11) &&& 0xffffffffffff).toNat =
      (0x5DEECE66D * s.value.toNat + 11) % 2 ^ 48 := by
  rw [toNat_and_mask]
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.mod_add_mod,
    Nat.mod_mod_of_dvd _ (show 2 ^ 48 ∣ 2 ^ 64 by decide)]

theorem toBitVec_next_fst (s : Rand48) : s.next.1.toBitVec.setWidth 48 = s.toState.next.1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [next, State.next, toState, rand48, BitVec.toNat_setWidth, UInt64.toNat_toBitVec,
    toNat_next, BitVec.toNat_ofNat, Nat.mod_mod]

theorem toState_next_snd (s : Rand48) : s.next.2.toState = s.toState.next.2 := by
  simp only [next, State.next, toState, rand48, toNat_next]

theorem toState_update (s : Rand48) (n : Nat) : (s.update n).toState = s.toState.update n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [update, State.update, ih, toState_next_snd]

theorem toState_init (seed : UInt64) : (init seed).toState = rand48.init seed.toNat := by
  unfold Config.init
  rw [ite_eq_right (by simp [rand48])]
  apply congrArg State.mk; apply Fin.ext
  simp only [init, toNat_and_mask, rand48]

/-- `toState` as a map of engines. -/
@[expose] def toStateHom : Engine.Hom Rand48 (State rand48) where
  state := toState
  output x := x.toBitVec.setWidth 48
  next_state s := Prod.ext (toBitVec_next_fst s).symm (toState_next_snd s).symm

end Rand48

end Random.LinearCongruential
