/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.SubtractWithCarry
public import ScalarArray.UInt32
public import ScalarArray.UInt64
import Std.Tactic.BVDecide

public section

/-! # RANLUX base generators on fixed-width words

Implementations of the subtract-with-carry generators `ranlux24_base` and `ranlux48_base` using
`UInt32` and `UInt64` words, kept unboxed in a `UInt32Array` or `UInt64Array` from
`lean4-scalar-arrays`. They produce the same outputs as the generic implementation in
`Random.Engine.SubtractWithCarry`, but are much faster since they avoid `BitVec` arithmetic. Both
`Std.Stream` and `Random.Engine` interfaces are provided, as well as conversions to and from the
generic states.

The agreement with the generic implementation is proved: `toState` commutes with `next` and
`update`, and the outputs of `next` agree after `toBitVec` and truncation. Initialization goes
through the generic implementation, which is not much slower since it only runs once.

Sample usage:
```
import Random.Engine.SubtractWithCarry.RanluxBase

open Random.SubtractWithCarry

#eval Ranlux24Base.init.next.1 -- 15039276
#eval (Ranlux48Base.init 12345).next.1 -- 118360775523179
```
-/

namespace Random.SubtractWithCarry

open ScalarArray

/-- State of the `ranlux24_base` generator on `UInt32` words. -/
structure Ranlux24Base where
  /-- The last `24` words, stored unboxed. -/
  data : UInt32Array
  /-- The data has `24` words. -/
  size_data : data.size = 24
  /-- Carry. -/
  carry : Bool
  /-- Index of the oldest word, which is replaced by the next word. -/
  index : Fin 24

namespace Ranlux24Base

attribute [simp] size_data

@[ext] protected theorem ext {s t : Ranlux24Base} (hd : s.data = t.data) (hc : s.carry = t.carry)
    (hi : s.index = t.index) : s = t := by
  cases s; cases t; cases hd; cases hc; cases hi; rfl

/-- The data of the state as a vector. -/
@[expose] def toVector (s : Ranlux24Base) : Vector UInt32 24 := ⟨s.data.toArray, by simp⟩

/-- The state with the given data, carry and index. -/
@[expose] def ofVector (data : Vector UInt32 24) (carry : Bool) (index : Fin 24) : Ranlux24Base :=
  ⟨.mk data.toArray, by simp, carry, index⟩

@[simp] theorem toVector_ofVector (data : Vector UInt32 24) (carry : Bool) (index : Fin 24) :
    (ofVector data carry index).toVector = data := rfl

@[simp] theorem carry_ofVector (data : Vector UInt32 24) (carry : Bool) (index : Fin 24) :
    (ofVector data carry index).carry = carry := rfl

@[simp] theorem index_ofVector (data : Vector UInt32 24) (carry : Bool) (index : Fin 24) :
    (ofVector data carry index).index = index := rfl

@[simp] theorem ofVector_toVector (s : Ranlux24Base) : ofVector s.toVector s.carry s.index = s := by
  ext <;> simp [ofVector, toVector]

/-- Mask for the low `24` bits. -/
abbrev mask : UInt32 := 0xffffff

/-- Truncate a word to `24` bits. -/
@[expose] def word (x : UInt32) : BitVec 24 := x.toBitVec.setWidth 24

/-- Convert to a generic `ranlux24_base` state. -/
def toState (s : Ranlux24Base) : State ranlux24_base := ⟨s.toVector.map word, s.carry, s.index⟩

/-- Convert from a generic `ranlux24_base` state. -/
def ofState (s : State ranlux24_base) : Ranlux24Base :=
  ofVector (s.data.map fun x => .ofBitVec (x.setWidth 32)) s.carry s.index

@[simp] theorem toState_ofState (s : State ranlux24_base) : (ofState s).toState = s := by
  cases s; simp [toState, ofState, word, Vector.map_map, Function.comp_def]

/-- Initialization given an optional seed, as for `std::ranlux24_base`; a seed of `0` stands for
the default seed `19780503`. -/
def init (seed : UInt32 := 0) : Ranlux24Base := ofState (ranlux24_base.init seed.toNat)

instance : Inhabited Ranlux24Base := ⟨init⟩

theorem toState_init (seed : UInt32) : (init seed).toState = ranlux24_base.init seed.toNat :=
  toState_ofState _

/-- Index of the word `X[i-s]`. -/
abbrev shortIndex (i : Fin 24) : Fin 24 :=
  if h : i.val < 10 then ⟨i.val + 14, by lia⟩ else ⟨i.val - 10, by lia⟩

/-- Index following `i`. -/
abbrev succIndex (i : Fin 24) : Fin 24 :=
  if h : i.val + 1 < 24 then ⟨i.val + 1, h⟩ else 0

/-- Subtract-with-carry iteration. -/
@[inline] def next (s : Ranlux24Base) : UInt32 × Ranlux24Base :=
  let i := s.index
  let j := shortIndex i
  let xr := s.data[i]'(by simp) &&& mask
  let xs := s.data[j]'(by simp) &&& mask
  let c := s.carry.toUInt32
  let y := (xs - xr - c) &&& mask
  let i' := succIndex i
  (y, ⟨s.data.set i y (by simp), by simp, xs < xr + c, i'⟩)

/-- Update the state by a number of generation steps (default 1). -/
def update (s : Ranlux24Base) : (steps : Nat := 1) → Ranlux24Base
  | 0 => s
  | steps+1 => s.next.2.update steps

instance : Std.Stream Ranlux24Base UInt32 where
  next? s := s.next

instance : Engine Ranlux24Base UInt32 where
  next := next
  toNat := UInt32.toNat
  min := 0
  max := mask

/-! ### Agreement with the generic implementation -/

private theorem word_sub (a b : UInt32) (c : Bool) :
    word ((a &&& mask) - (b &&& mask) - c.toUInt32 &&& mask) =
      word a - word b - (if c then 1 else 0) := by
  cases c <;> simp [word] <;> bv_decide

private theorem carry_eq (a b : UInt32) (c : Bool) :
    decide ((a &&& mask) < (b &&& mask) + c.toUInt32) =
      decide ((word a).toNat < (word b).toNat + (if c then (1 : BitVec 24) else 0).toNat) := by
  have h1 : (a &&& mask).toNat = a.toNat % 2 ^ 24 := by
    simpa using UInt32.toNat_and a mask ▸ Nat.and_two_pow_sub_one_eq_mod a.toNat 24
  have h2 : (b &&& mask).toNat = b.toNat % 2 ^ 24 := by
    simpa using UInt32.toNat_and b mask ▸ Nat.and_two_pow_sub_one_eq_mod b.toNat 24
  cases c <;> simp [word, UInt32.lt_iff_toNat_lt, UInt32.toNat_add, h1, h2, Bool.toUInt32] <;> lia

theorem next_ofVector (d : Vector UInt32 24) (c : Bool) (i : Fin 24) :
    (ofVector d c i).next =
      let y := (d[shortIndex i] &&& mask) - (d[i] &&& mask) - c.toUInt32 &&& mask
      (y, ofVector (d.set i y) ((d[shortIndex i] &&& mask) < (d[i] &&& mask) + c.toUInt32)
        (succIndex i)) := by
  simp only [next, ofVector]
  refine Prod.ext rfl ?_
  simp only [Ranlux24Base.mk.injEq, and_true]
  refine ⟨?_, rfl⟩
  apply UInt32Array.ext
  simp
  rfl

theorem toState_next (s : Ranlux24Base) :
    (s.next.1 |> word, s.next.2.toState) = s.toState.next := by
  rw [← ofVector_toVector s]
  generalize s.toVector = d
  generalize s.carry = c
  generalize s.index = i
  have hj : (⟨(i.val + (24 - 10)) % 24, Nat.mod_lt _ (by decide)⟩ : Fin 24) = shortIndex i := by
    simp only [shortIndex]; split <;> ext <;> simp <;> lia
  have hi : (⟨(i.val + 1) % 24, Nat.mod_lt _ (by decide)⟩ : Fin 24) = succIndex i := by
    simp only [succIndex]; split <;> ext <;> simp <;> lia
  rw [next_ofVector]
  simp only [toState, toVector_ofVector, carry_ofVector, index_ofVector, State.next,
    Vector.map_set, Fin.getElem_fin, Vector.getElem_map, word_sub, carry_eq, hj, hi]
  rfl

theorem word_next_fst (s : Ranlux24Base) : word s.next.1 = s.toState.next.1 :=
  congrArg Prod.fst (toState_next s)

theorem toState_next_snd (s : Ranlux24Base) : s.next.2.toState = s.toState.next.2 :=
  congrArg Prod.snd (toState_next s)

theorem toState_update (s : Ranlux24Base) (n : Nat) :
    (s.update n).toState = s.toState.update n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [update, State.update, ih, toState_next_snd]

/-- `toState` as a map of engines. -/
@[expose] def toStateHom : Engine.Hom Ranlux24Base (State ranlux24_base) where
  state := toState
  output := word
  next_state s := Prod.ext (word_next_fst s).symm (toState_next_snd s).symm

end Ranlux24Base

/-- State of the `ranlux48_base` generator on `UInt64` words. -/
structure Ranlux48Base where
  /-- The last `12` words, stored unboxed. -/
  data : UInt64Array
  /-- The data has `12` words. -/
  size_data : data.size = 12
  /-- Carry. -/
  carry : Bool
  /-- Index of the oldest word, which is replaced by the next word. -/
  index : Fin 12

namespace Ranlux48Base

attribute [simp] size_data

@[ext] protected theorem ext {s t : Ranlux48Base} (hd : s.data = t.data) (hc : s.carry = t.carry)
    (hi : s.index = t.index) : s = t := by
  cases s; cases t; cases hd; cases hc; cases hi; rfl

/-- The data of the state as a vector. -/
@[expose] def toVector (s : Ranlux48Base) : Vector UInt64 12 := ⟨s.data.toArray, by simp⟩

/-- The state with the given data, carry and index. -/
@[expose] def ofVector (data : Vector UInt64 12) (carry : Bool) (index : Fin 12) : Ranlux48Base :=
  ⟨.mk data.toArray, by simp, carry, index⟩

@[simp] theorem toVector_ofVector (data : Vector UInt64 12) (carry : Bool) (index : Fin 12) :
    (ofVector data carry index).toVector = data := rfl

@[simp] theorem carry_ofVector (data : Vector UInt64 12) (carry : Bool) (index : Fin 12) :
    (ofVector data carry index).carry = carry := rfl

@[simp] theorem index_ofVector (data : Vector UInt64 12) (carry : Bool) (index : Fin 12) :
    (ofVector data carry index).index = index := rfl

@[simp] theorem ofVector_toVector (s : Ranlux48Base) : ofVector s.toVector s.carry s.index = s := by
  ext <;> simp [ofVector, toVector]

/-- Mask for the low `48` bits. -/
abbrev mask : UInt64 := 0xffffffffffff

/-- Truncate a word to `48` bits. -/
@[expose] def word (x : UInt64) : BitVec 48 := x.toBitVec.setWidth 48

/-- Convert to a generic `ranlux48_base` state. -/
def toState (s : Ranlux48Base) : State ranlux48_base := ⟨s.toVector.map word, s.carry, s.index⟩

/-- Convert from a generic `ranlux48_base` state. -/
def ofState (s : State ranlux48_base) : Ranlux48Base :=
  ofVector (s.data.map fun x => .ofBitVec (x.setWidth 64)) s.carry s.index

@[simp] theorem toState_ofState (s : State ranlux48_base) : (ofState s).toState = s := by
  cases s; simp [toState, ofState, word, Vector.map_map, Function.comp_def]

/-- Initialization given an optional seed, as for `std::ranlux48_base`; a seed of `0` stands for
the default seed `19780503`. -/
def init (seed : UInt64 := 0) : Ranlux48Base := ofState (ranlux48_base.init seed.toNat)

instance : Inhabited Ranlux48Base := ⟨init⟩

theorem toState_init (seed : UInt64) : (init seed).toState = ranlux48_base.init seed.toNat :=
  toState_ofState _

/-- Index of the word `X[i-s]`. -/
abbrev shortIndex (i : Fin 12) : Fin 12 :=
  if h : i.val < 5 then ⟨i.val + 7, by lia⟩ else ⟨i.val - 5, by lia⟩

/-- Index following `i`. -/
abbrev succIndex (i : Fin 12) : Fin 12 :=
  if h : i.val + 1 < 12 then ⟨i.val + 1, h⟩ else 0

/-- Subtract-with-carry iteration. -/
@[inline] def next (s : Ranlux48Base) : UInt64 × Ranlux48Base :=
  let i := s.index
  let j := shortIndex i
  let xr := s.data[i]'(by simp) &&& mask
  let xs := s.data[j]'(by simp) &&& mask
  let c := s.carry.toUInt64
  let y := (xs - xr - c) &&& mask
  let i' := succIndex i
  (y, ⟨s.data.set i y (by simp), by simp, xs < xr + c, i'⟩)

/-- Update the state by a number of generation steps (default 1). -/
def update (s : Ranlux48Base) : (steps : Nat := 1) → Ranlux48Base
  | 0 => s
  | steps+1 => s.next.2.update steps

instance : Std.Stream Ranlux48Base UInt64 where
  next? s := s.next

instance : Engine Ranlux48Base UInt64 where
  next := next
  toNat := UInt64.toNat
  min := 0
  max := mask

/-! ### Agreement with the generic implementation -/

private theorem word_sub (a b : UInt64) (c : Bool) :
    word ((a &&& mask) - (b &&& mask) - c.toUInt64 &&& mask) =
      word a - word b - (if c then 1 else 0) := by
  cases c <;> simp [word] <;> bv_decide

private theorem carry_eq (a b : UInt64) (c : Bool) :
    decide ((a &&& mask) < (b &&& mask) + c.toUInt64) =
      decide ((word a).toNat < (word b).toNat + (if c then (1 : BitVec 48) else 0).toNat) := by
  have h1 : (a &&& mask).toNat = a.toNat % 2 ^ 48 := by
    simpa using UInt64.toNat_and a mask ▸ Nat.and_two_pow_sub_one_eq_mod a.toNat 48
  have h2 : (b &&& mask).toNat = b.toNat % 2 ^ 48 := by
    simpa using UInt64.toNat_and b mask ▸ Nat.and_two_pow_sub_one_eq_mod b.toNat 48
  cases c <;> simp [word, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, h1, h2, Bool.toUInt64] <;> lia

theorem next_ofVector (d : Vector UInt64 12) (c : Bool) (i : Fin 12) :
    (ofVector d c i).next =
      let y := (d[shortIndex i] &&& mask) - (d[i] &&& mask) - c.toUInt64 &&& mask
      (y, ofVector (d.set i y) ((d[shortIndex i] &&& mask) < (d[i] &&& mask) + c.toUInt64)
        (succIndex i)) := by
  simp only [next, ofVector]
  refine Prod.ext rfl ?_
  simp only [Ranlux48Base.mk.injEq, and_true]
  refine ⟨?_, rfl⟩
  apply UInt64Array.ext
  simp
  rfl

theorem toState_next (s : Ranlux48Base) :
    (s.next.1 |> word, s.next.2.toState) = s.toState.next := by
  rw [← ofVector_toVector s]
  generalize s.toVector = d
  generalize s.carry = c
  generalize s.index = i
  have hj : (⟨(i.val + (12 - 5)) % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12) = shortIndex i := by
    simp only [shortIndex]; split <;> ext <;> simp <;> lia
  have hi : (⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12) = succIndex i := by
    simp only [succIndex]; split <;> ext <;> simp <;> lia
  rw [next_ofVector]
  simp only [toState, toVector_ofVector, carry_ofVector, index_ofVector, State.next,
    Vector.map_set, Fin.getElem_fin, Vector.getElem_map, word_sub, carry_eq, hj, hi]
  rfl

theorem word_next_fst (s : Ranlux48Base) : word s.next.1 = s.toState.next.1 :=
  congrArg Prod.fst (toState_next s)

theorem toState_next_snd (s : Ranlux48Base) : s.next.2.toState = s.toState.next.2 :=
  congrArg Prod.snd (toState_next s)

theorem toState_update (s : Ranlux48Base) (n : Nat) :
    (s.update n).toState = s.toState.update n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [update, State.update, ih, toState_next_snd]

/-- `toState` as a map of engines. -/
@[expose] def toStateHom : Engine.Hom Ranlux48Base (State ranlux48_base) where
  state := toState
  output := word
  next_state s := Prod.ext (word_next_fst s).symm (toState_next_snd s).symm

end Ranlux48Base

end Random.SubtractWithCarry
