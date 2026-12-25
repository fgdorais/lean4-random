/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.Xoshiro
import Std.Tactic.BVDecide

public section

/-! # Xoshiro++ generators on fixed-width words

Implementations of xoshiro256++ and xoshiro128++ on `UInt64` and `UInt32` words. `Xoshiro256PP`
and `Xoshiro128PP` produce the same outputs as the generic implementation in
`Random.Engine.Xoshiro` with the configurations `xoshiro256pp` and `xoshiro128pp`, but are much
faster since they avoid `BitVec` arithmetic. Both `Std.Stream` and `Random.Engine` interfaces are
provided, as well as conversions to and from the generic states.

The agreement with the generic implementation is proved: `toState` commutes with `next`, `update`,
`jump` and `longJump`, and the outputs of `next` agree after `toBitVec`.

Sample usage:
```
import Random.Engine.Xoshiro.PlusPlus

open Random.Xoshiro

#eval (Xoshiro256PP.mk 1 2 3 4).next.1 -- 41943041
#eval (Xoshiro128PP.mk 1 2 3 4).next.1 -- 641
```
-/

namespace Random.Xoshiro

/-- State of the xoshiro256++ generator: four words, not all zero. -/
structure Xoshiro256PP where
  /-- First word. -/
  s0 : UInt64
  /-- Second word. -/
  s1 : UInt64
  /-- Third word. -/
  s2 : UInt64
  /-- Fourth word. -/
  s3 : UInt64
deriving Inhabited, BEq, Repr

namespace Xoshiro256PP

/-- Rotate a word left by `k`, for `0 < k < 64`. -/
@[inline, expose] def rotl (x : UInt64) (k : UInt64) : UInt64 := x <<< k ||| x >>> (64 - k)

/-- One step of the linear engine. -/
@[inline, expose] def step (s : Xoshiro256PP) : Xoshiro256PP :=
  let t := s.s1 <<< 17
  let s2 := s.s2 ^^^ s.s0
  let s3 := s.s3 ^^^ s.s1
  let s1 := s.s1 ^^^ s2
  let s0 := s.s0 ^^^ s3
  ⟨s0, s1, s2 ^^^ t, rotl s3 45⟩

/-- The output of the current state and the next state. -/
@[inline, expose] def next (s : Xoshiro256PP) : UInt64 × Xoshiro256PP :=
  (rotl (s.s0 + s.s3) 23 + s.s0, s.step)

/-- Update the state by a number of generation steps (default 1). -/
@[expose] def update (s : Xoshiro256PP) : (steps : Nat := 1) → Xoshiro256PP
  | 0 => s
  | steps+1 => s.step.update steps

instance : Std.Stream Xoshiro256PP UInt64 where
  next? s := s.next

instance : Engine Xoshiro256PP UInt64 where
  next := next
  toNat := UInt64.toNat
  min := 0
  max := 0xffffffffffffffff

/-- Convert to a generic `xoshiro256pp` state. -/
@[expose] def toState (s : Xoshiro256PP) : State xoshiro256pp :=
  ⟨#v[s.s0.toBitVec, s.s1.toBitVec, s.s2.toBitVec, s.s3.toBitVec]⟩

/-- Convert from a generic `xoshiro256pp` state. -/
@[expose] def ofState (s : State xoshiro256pp) : Xoshiro256PP :=
  ⟨.ofBitVec s.data[0], .ofBitVec s.data[1], .ofBitVec s.data[2], .ofBitVec s.data[3]⟩

/-- Jump ahead by the polynomial `poly`, as `State.jumpBy`. -/
@[expose] def jumpBy (s : Xoshiro256PP) (poly : List Nat) : Xoshiro256PP :=
  ofState (s.toState.jumpBy poly)

/-- `jump()`: jump ahead by `2 ^ 128` steps. -/
@[expose] def jump (s : Xoshiro256PP) : Xoshiro256PP := ofState s.toState.jump

/-- `long_jump()`: jump ahead by `2 ^ 192` steps. -/
@[expose] def longJump (s : Xoshiro256PP) : Xoshiro256PP := ofState s.toState.longJump

@[simp] theorem toState_ofState (s : State xoshiro256pp) : (ofState s).toState = s := by
  apply congrArg State.mk
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [ofState]

@[simp] theorem ofState_toState (s : Xoshiro256PP) : ofState s.toState = s := by
  cases s; rfl

/-! ### Agreement with the generic implementation -/

theorem toBitVec_next_fst (s : Xoshiro256PP) : s.next.1.toBitVec = s.toState.next.1 := by
  simp only [next, State.next, State.output, toState, xoshiro256pp, xoshiro256, rotl,
    Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    UInt64.toBitVec_add, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, UInt64.toBitVec_sub]
  bv_decide

theorem toState_step (s : Xoshiro256PP) : s.step.toState = s.toState.step := by
  simp only [step, State.step, toState, xoshiro256pp, xoshiro256, rotl,
    Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    UInt64.toBitVec_xor, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, UInt64.toBitVec_sub]
  congr 4 <;> bv_decide

theorem toState_next_snd (s : Xoshiro256PP) : s.next.2.toState = s.toState.next.2 :=
  toState_step s

theorem toState_update (s : Xoshiro256PP) (n : Nat) :
    (s.update n).toState = s.toState.update n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [update, State.update, ih, toState_step]

theorem toState_jump (s : Xoshiro256PP) : s.jump.toState = s.toState.jump := by
  simp [jump]

theorem toState_longJump (s : Xoshiro256PP) : s.longJump.toState = s.toState.longJump := by
  simp [longJump]

/-- `toState` as a map of engines. -/
@[expose] def toStateHom : Engine.Hom Xoshiro256PP (State xoshiro256pp) where
  state := toState
  output := UInt64.toBitVec
  next_state s := Prod.ext (toBitVec_next_fst s).symm (toState_next_snd s).symm

end Xoshiro256PP

/-- State of the xoshiro128++ generator: four words, not all zero. -/
structure Xoshiro128PP where
  /-- First word. -/
  s0 : UInt32
  /-- Second word. -/
  s1 : UInt32
  /-- Third word. -/
  s2 : UInt32
  /-- Fourth word. -/
  s3 : UInt32
deriving Inhabited, BEq, Repr

namespace Xoshiro128PP

/-- Rotate a word left by `k`, for `0 < k < 32`. -/
@[inline, expose] def rotl (x : UInt32) (k : UInt32) : UInt32 := x <<< k ||| x >>> (32 - k)

/-- One step of the linear engine. -/
@[inline, expose] def step (s : Xoshiro128PP) : Xoshiro128PP :=
  let t := s.s1 <<< 9
  let s2 := s.s2 ^^^ s.s0
  let s3 := s.s3 ^^^ s.s1
  let s1 := s.s1 ^^^ s2
  let s0 := s.s0 ^^^ s3
  ⟨s0, s1, s2 ^^^ t, rotl s3 11⟩

/-- The output of the current state and the next state. -/
@[inline, expose] def next (s : Xoshiro128PP) : UInt32 × Xoshiro128PP :=
  (rotl (s.s0 + s.s3) 7 + s.s0, s.step)

/-- Update the state by a number of generation steps (default 1). -/
@[expose] def update (s : Xoshiro128PP) : (steps : Nat := 1) → Xoshiro128PP
  | 0 => s
  | steps+1 => s.step.update steps

instance : Std.Stream Xoshiro128PP UInt32 where
  next? s := s.next

instance : Engine Xoshiro128PP UInt32 where
  next := next
  toNat := UInt32.toNat
  min := 0
  max := 0xffffffff

/-- Convert to a generic `xoshiro128pp` state. -/
@[expose] def toState (s : Xoshiro128PP) : State xoshiro128pp :=
  ⟨#v[s.s0.toBitVec, s.s1.toBitVec, s.s2.toBitVec, s.s3.toBitVec]⟩

/-- Convert from a generic `xoshiro128pp` state. -/
@[expose] def ofState (s : State xoshiro128pp) : Xoshiro128PP :=
  ⟨.ofBitVec s.data[0], .ofBitVec s.data[1], .ofBitVec s.data[2], .ofBitVec s.data[3]⟩

/-- Jump ahead by the polynomial `poly`, as `State.jumpBy`. -/
@[expose] def jumpBy (s : Xoshiro128PP) (poly : List Nat) : Xoshiro128PP :=
  ofState (s.toState.jumpBy poly)

/-- `jump()`: jump ahead by `2 ^ 64` steps. -/
@[expose] def jump (s : Xoshiro128PP) : Xoshiro128PP := ofState s.toState.jump

/-- `long_jump()`: jump ahead by `2 ^ 96` steps. -/
@[expose] def longJump (s : Xoshiro128PP) : Xoshiro128PP := ofState s.toState.longJump

@[simp] theorem toState_ofState (s : State xoshiro128pp) : (ofState s).toState = s := by
  apply congrArg State.mk
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [ofState]

@[simp] theorem ofState_toState (s : Xoshiro128PP) : ofState s.toState = s := by
  cases s; rfl

/-! ### Agreement with the generic implementation -/

theorem toBitVec_next_fst (s : Xoshiro128PP) : s.next.1.toBitVec = s.toState.next.1 := by
  simp only [next, State.next, State.output, toState, xoshiro128pp, xoshiro128, rotl,
    Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    UInt32.toBitVec_add, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt32.toBitVec_shiftRight, UInt32.toBitVec_sub]
  bv_decide

theorem toState_step (s : Xoshiro128PP) : s.step.toState = s.toState.step := by
  simp only [step, State.step, toState, xoshiro128pp, xoshiro128, rotl,
    Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    UInt32.toBitVec_xor, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt32.toBitVec_shiftRight, UInt32.toBitVec_sub]
  congr 4 <;> bv_decide

theorem toState_next_snd (s : Xoshiro128PP) : s.next.2.toState = s.toState.next.2 :=
  toState_step s

theorem toState_update (s : Xoshiro128PP) (n : Nat) :
    (s.update n).toState = s.toState.update n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [update, State.update, ih, toState_step]

theorem toState_jump (s : Xoshiro128PP) : s.jump.toState = s.toState.jump := by
  simp [jump]

theorem toState_longJump (s : Xoshiro128PP) : s.longJump.toState = s.toState.longJump := by
  simp [longJump]

/-- `toState` as a map of engines. -/
@[expose] def toStateHom : Engine.Hom Xoshiro128PP (State xoshiro128pp) where
  state := toState
  output := UInt32.toBitVec
  next_state s := Prod.ext (toBitVec_next_fst s).symm (toState_next_snd s).symm

end Xoshiro128PP

end Random.Xoshiro
