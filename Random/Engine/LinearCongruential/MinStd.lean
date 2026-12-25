/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.LinearCongruential

public section

/-! # Minimal standard generators on fixed-width words

Implementation of the "minimal standard" linear congruential generators `x ↦ a * x % (2 ^ 31 - 1)`
using `UInt32` states and `UInt64` arithmetic. `MinStd a` produces the same outputs as the
generic implementation in `Random.Engine.LinearCongruential` with the configuration `minstd a`, but is
much faster since it avoids `Nat` and `BitVec` arithmetic. `MinStdRand0` and `MinStdRand` agree
with `std::minstd_rand0` and `std::minstd_rand`. Both `Std.Stream` and `Random.Engine` interfaces
are provided, as well as conversions to and from the generic states.

The agreement with the generic implementation is proved: `toState` commutes with `init`, `next`
and `update`, and the outputs of `next` agree after `toBitVec`.

Sample usage:
```
import Random.Engine.LinearCongruential.MinStd

open Random.LinearCongruential

#eval (MinStd.init : MinStdRand).next.1 -- 48271
```
-/

namespace Random.LinearCongruential

/-- State of the minimal standard generator with multiplier `a`. -/
structure MinStd (a : UInt32) where
  /-- Current value. -/
  value : UInt32
  /-- The value is less than the modulus. -/
  lt : value.toNat < 2147483647

/-- State of the `std::minstd_rand0` generator. -/
abbrev MinStdRand0 := MinStd 16807

/-- State of the `std::minstd_rand` generator. -/
abbrev MinStdRand := MinStd 48271

namespace MinStd
variable {a : UInt32}

private theorem toNat_mulMod (a x : UInt32) :
    (a.toUInt64 * x.toUInt64 % 2147483647).toUInt32.toNat = a.toNat * x.toNat % 2147483647 := by
  have : a.toNat * x.toNat < 2 ^ 64 :=
    calc a.toNat * x.toNat < 2^32 * 2^32 := Nat.mul_lt_mul'' a.toNat_lt x.toNat_lt
      _ = 2^64 := by decide
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_mod, UInt64.toNat_mul, UInt32.toNat_toUInt64]
  rw [Nat.mod_eq_of_lt this]
  exact Nat.mod_eq_of_lt (by lia)

/-- Initialization given an optional seed: the state is `seed % (2 ^ 31 - 1)`, except that `1` is
used instead of `0`, as for C++. -/
def init (seed : UInt32 := 1) : MinStd a :=
  let x := seed % 2147483647
  if h : x = 0 then ⟨1, by decide⟩ else
    ⟨x, by simp only [x, UInt32.toNat_mod]; exact Nat.mod_lt _ (by decide)⟩

instance : Inhabited (MinStd a) := ⟨init⟩

/-- Minimal standard iteration: the output is the new state. -/
@[inline] def next (s : MinStd a) : UInt32 × MinStd a :=
  let x := (a.toUInt64 * s.value.toUInt64 % 2147483647).toUInt32
  (x, ⟨x, by simp only [x, toNat_mulMod]; exact Nat.mod_lt _ (by decide)⟩)

/-- Update the state by a number of generation steps (default 1). -/
def update (s : MinStd a) : (steps : Nat := 1) → MinStd a
  | 0 => s
  | steps+1 => s.next.2.update steps

instance : Std.Stream (MinStd a) UInt32 where
  next? s := s.next

instance : Engine (MinStd a) UInt32 where
  next := next
  toNat := UInt32.toNat
  min := 1
  max := 2147483646

/-- Convert to a generic `minstd a` state. -/
def toState (s : MinStd a) : State (minstd a.toNat) := ⟨⟨s.value.toNat, s.lt⟩⟩

/-- Convert from a generic `minstd a` state. -/
def ofState (s : State (minstd a.toNat)) : MinStd a :=
  ⟨s.value.val.toUInt32, by
    have : s.value.val < 2147483647 := s.value.isLt
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by lia)]
    exact this⟩

@[simp] theorem toState_ofState (s : State (minstd a.toNat)) : (ofState s).toState = s := by
  have : s.value.val < 2147483647 := s.value.isLt
  simp only [toState, ofState, Nat.toUInt32_eq, UInt32.toNat_ofNat']
  congr; rw [Nat.mod_eq_of_lt (by lia)]

@[simp] theorem ofState_toState (s : MinStd a) : ofState s.toState = s := by
  simp [toState, ofState]

/-! ### Agreement with the generic implementation -/

theorem toBitVec_next_fst (s : MinStd a) : s.next.1.toBitVec = s.toState.next.1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [next, State.next, toState, minstd, UInt32.toNat_toBitVec, toNat_mulMod,
    Nat.add_zero, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (b := 2 ^ 32) (by lia)]

theorem toState_next_snd (s : MinStd a) : s.next.2.toState = s.toState.next.2 := by
  simp only [next, State.next, toState, minstd, toNat_mulMod, Nat.add_zero]

theorem toState_update (s : MinStd a) (n : Nat) : (s.update n).toState = s.toState.update n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [update, State.update, ih, toState_next_snd]

theorem toState_init (seed : UInt32) :
    (init seed : MinStd a).toState = (minstd a.toNat).init seed.toNat := by
  simp only [init, Config.init, minstd]
  split <;> rename_i h <;> rw [← UInt32.toNat_inj] at h <;> simp at h <;>
    simp [h, toState] <;> rfl

/-- `toState` as a map of engines. -/
@[expose] def toStateHom : Engine.Hom (MinStd a) (State (minstd a.toNat)) where
  state := toState
  output := UInt32.toBitVec
  next_state s := Prod.ext (toBitVec_next_fst s).symm (toState_next_snd s).symm

end MinStd

end Random.LinearCongruential
