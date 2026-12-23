/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.MersenneTwister
import all Random.MersenneTwister

public section

/-! # Standard Mersenne Twisters on fixed-width words

Implementations of the standard 32-bit MT19937 and 64-bit MT19937-64 Mersenne Twisters using
`UInt32` and `UInt64` words. They produce the same outputs as the generic implementation in
`Random.MersenneTwister` with the configurations `mt19937` and `mt19937_64`, but are much faster
since they avoid `BitVec` arithmetic. Both `Std.Stream` interfaces are provided, as well as
conversions to and from the generic states.

The agreement with the generic implementation is proved: `toState` commutes with `init`, `twist`,
`update` and `next`, and the outputs of `next` agree after `toBitVec`.

Sample usage:
```
import Random.MersenneTwister.MT19937

open Random.MersenneTwister

#eval (MT19937.init 5489).next.1 -- 3499211612
#eval (MT19937_64.init 5489).next.1 -- 14514284786278117030
```
-/

namespace Random.MersenneTwister

/-- State of the standard 32-bit Mersenne Twister (MT19937) on `UInt32` words. -/
structure MT19937 where
  /-- Data for current state. -/
  data : Vector UInt32 624
  /-- Current data index. -/
  index : Fin 624

namespace MT19937

/-- MT19937 initialization given an optional seed (default `4357`, as for `mt19937`). -/
def init (seed : UInt32 := 4357) : MT19937 :=
  ⟨loop seed (.emptyWithCapacity 624) (Nat.zero_le _), 0⟩
where
  /-- Inner loop for MT19937 initialization. -/
  loop (w : UInt32) (v : Array UInt32) (h : v.size ≤ 624) : Vector UInt32 624 :=
    if heq : v.size = 624 then ⟨v, heq⟩ else
      let v := v.push w
      let w := (1812433253 : UInt32) * (w ^^^ (w >>> 30)) + v.size.toUInt32
      loop w v (by simp only [v, Array.size_push]; omega)

/-- Apply the twisting transformation to the given state. -/
@[inline] def twist : MT19937 → MT19937
  | ⟨data, i⟩ =>
    let i₁ : Fin 624 := if h : i.val + 1 < 624 then ⟨i.val + 1, h⟩ else 0
    let y := data[i] &&& 0x80000000 ||| data[i₁] &&& 0x7fffffff
    let x := data[i + 397] ^^^ y >>> 1 ^^^ (if y &&& 1 == 0 then 0 else 0x9908b0df)
    ⟨data.set i x, i₁⟩

/-- Update the state by a number of generation steps (default 1). -/
def update (state : MT19937) : (steps : Nat := 1) → MT19937
  | 0 => state
  | steps+1 => state.twist.update steps

/-- Tempering step for MT19937. -/
@[inline] def temper (x : UInt32) : UInt32 :=
  let x := x ^^^ x >>> 11
  let x := x ^^^ x <<< 7 &&& 0x9d2c5680
  let x := x ^^^ x <<< 15 &&& 0xefc60000
  x ^^^ x >>> 18

/-- MT19937 iteration. -/
@[inline] def next (state : MT19937) : UInt32 × MT19937 :=
  let i := state.index
  let s := state.twist
  (temper s.data[i], s)

instance : Std.Stream MT19937 UInt32 where
  next? s := s.next

/-- Convert to a generic `mt19937` state. -/
def toState (s : MT19937) : State mt19937 := ⟨s.data.map UInt32.toBitVec, s.index⟩

/-- Convert from a generic `mt19937` state. -/
def ofState (s : State mt19937) : MT19937 := ⟨s.data.map UInt32.ofBitVec, s.index⟩

/-! ### Agreement with the generic implementation -/

private theorem uMask_eq : mt19937.uMask = 0x80000000#32 := rfl
private theorem lMask_eq : mt19937.lMask = 0x7fffffff#32 := rfl

private theorem and_one_eq_zero (y : UInt32) : (y &&& 1 = 0) ↔ y.toBitVec[0] = false := by
  rw [← UInt32.toBitVec_inj]
  simp only [UInt32.toBitVec_and]
  constructor
  · intro h; have := congrArg (·[0]) h; simpa using this
  · intro h; ext j hj
    simp
    rintro hy rfl; simp_all

private theorem twist_word (a b c : UInt32) :
    (c ^^^ (a &&& 0x80000000 ||| b &&& 0x7fffffff) >>> 1 ^^^
      (if (a &&& 0x80000000 ||| b &&& 0x7fffffff) &&& 1 == 0 then 0 else 0x9908b0df)).toBitVec =
    c.toBitVec ^^^
      (let y := a.toBitVec &&& 0x80000000#32 ||| b.toBitVec &&& 0x7fffffff#32
       bif y[0] then y >>> 1 ^^^ 0x9908b0df#32 else y >>> 1) := by
  generalize hy : a &&& 0x80000000 ||| b &&& 0x7fffffff = y
  have : a.toBitVec &&& 0x80000000#32 ||| b.toBitVec &&& 0x7fffffff#32 = y.toBitVec := by
    rw [← hy]; simp
  simp only [this]
  by_cases h : y.toBitVec[0] <;> simp [h, and_one_eq_zero, BitVec.xor_assoc]

theorem toState_twist (s : MT19937) : s.twist.toState = s.toState.twist := by
  cases s with | mk data i =>
  have hm (j : Fin 624) : (data.map UInt32.toBitVec)[j] = data[j].toBitVec :=
    Vector.getElem_map _ j.isLt
  simp only [twist, toState, State.twist, uMask_eq, lMask_eq]
  simp only [mt19937]
  simp only [Vector.map_set, hm]
  rw [twist_word]
  rfl

private theorem temper_eq (x : UInt32) :
    (temper x).toBitVec = State.next.temper (cfg := mt19937) x.toBitVec := by
  simp only [temper, State.next.temper, mt19937]
  have (y : BitVec 32) : y &&& 4294967295#32 = y := by
    rw [show (4294967295#32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes]
  simp [this]

theorem toBitVec_next_fst (s : MT19937) : s.next.1.toBitVec = s.toState.next.1 := by
  simp only [next, State.next, ← toState_twist, temper_eq]
  cases s with | mk data i =>
  simp [toState]

theorem toState_next_snd (s : MT19937) : s.next.2.toState = s.toState.next.2 := by
  simp only [next, State.next, toState_twist]

private theorem toState_init_loop (w : UInt32) (v : Array UInt32) (h : v.size ≤ 624) :
    (init.loop w v h).map UInt32.toBitVec =
      Config.init.loop mt19937 w.toBitVec (v.map UInt32.toBitVec) (by simpa using h) := by
  fun_induction init.loop w v h with
  | case1 w v h heq =>
    rw [Config.init.loop.eq_def]
    simp [heq]
  | case2 w v h hne v' w' ih =>
    rw [Config.init.loop.eq_def]
    rw [ih]
    simp [hne, w', v']
    congr 2
    rw [UInt32.toBitVec_ofNat', BitVec.ofNat_add]

theorem toState_init (seed : UInt32) : (init seed).toState = mt19937.init seed.toBitVec := by
  simp only [init, toState, Config.init, toState_init_loop]
  simp [Array.mkEmpty]

theorem toState_update (s : MT19937) (n : Nat) : (s.update n).toState = s.toState.update n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [update, State.update, ih, toState_twist]

@[simp] theorem toState_ofState (s : State mt19937) : (ofState s).toState = s := by
  cases s; simp [toState, ofState, Vector.map_map, Function.comp_def]

@[simp] theorem ofState_toState (s : MT19937) : ofState s.toState = s := by
  cases s; simp [toState, ofState, Vector.map_map, Function.comp_def]


end MT19937

/-- State of the standard 64-bit Mersenne Twister (MT19937-64) on `UInt64` words. -/
structure MT19937_64 where
  /-- Data for current state. -/
  data : Vector UInt64 312
  /-- Current data index. -/
  index : Fin 312

namespace MT19937_64

/-- MT19937-64 initialization given an optional seed (default `19650218`, as for `mt19937_64`). -/
def init (seed : UInt64 := 19650218) : MT19937_64 :=
  ⟨loop seed (.emptyWithCapacity 312) (Nat.zero_le _), 0⟩
where
  /-- Inner loop for MT19937-64 initialization. -/
  loop (w : UInt64) (v : Array UInt64) (h : v.size ≤ 312) : Vector UInt64 312 :=
    if heq : v.size = 312 then ⟨v, heq⟩ else
      let v := v.push w
      let w := (6364136223846793005 : UInt64) * (w ^^^ (w >>> 62)) + v.size.toUInt64
      loop w v (by simp only [v, Array.size_push]; omega)

/-- Apply the twisting transformation to the given state. -/
@[inline] def twist : MT19937_64 → MT19937_64
  | ⟨data, i⟩ =>
    let i₁ : Fin 312 := if h : i.val + 1 < 312 then ⟨i.val + 1, h⟩ else 0
    let y := data[i] &&& 0xffffffff80000000 ||| data[i₁] &&& 0x7fffffff
    let x := data[i + 156] ^^^ y >>> 1 ^^^ (if y &&& 1 == 0 then 0 else 0xb5026f5aa96619e9)
    ⟨data.set i x, i₁⟩

/-- Update the state by a number of generation steps (default 1). -/
def update (state : MT19937_64) : (steps : Nat := 1) → MT19937_64
  | 0 => state
  | steps+1 => state.twist.update steps

/-- Tempering step for MT19937-64. -/
@[inline] def temper (x : UInt64) : UInt64 :=
  let x := x ^^^ x >>> 29 &&& 0x5555555555555555
  let x := x ^^^ x <<< 17 &&& 0x71d67fffeda60000
  let x := x ^^^ x <<< 37 &&& 0xfff7eee000000000
  x ^^^ x >>> 43

/-- MT19937-64 iteration. -/
@[inline] def next (state : MT19937_64) : UInt64 × MT19937_64 :=
  let i := state.index
  let s := state.twist
  (temper s.data[i], s)

instance : Std.Stream MT19937_64 UInt64 where
  next? s := s.next

/-- Convert to a generic `mt19937_64` state. -/
def toState (s : MT19937_64) : State mt19937_64 := ⟨s.data.map UInt64.toBitVec, s.index⟩

/-- Convert from a generic `mt19937_64` state. -/
def ofState (s : State mt19937_64) : MT19937_64 := ⟨s.data.map UInt64.ofBitVec, s.index⟩

/-! ### Agreement with the generic implementation -/

private theorem uMask_eq : mt19937_64.uMask = 0xffffffff80000000#64 := rfl
private theorem lMask_eq : mt19937_64.lMask = 0x7fffffff#64 := rfl

private theorem and_one_eq_zero (y : UInt64) : (y &&& 1 = 0) ↔ y.toBitVec[0] = false := by
  rw [← UInt64.toBitVec_inj]
  simp only [UInt64.toBitVec_and]
  constructor
  · intro h; have := congrArg (·[0]) h; simpa using this
  · intro h; ext j hj
    simp
    rintro hy rfl; simp_all

private theorem twist_word (a b c : UInt64) :
    (c ^^^ (a &&& 0xffffffff80000000 ||| b &&& 0x7fffffff) >>> 1 ^^^
      (if (a &&& 0xffffffff80000000 ||| b &&& 0x7fffffff) &&& 1 == 0 then 0
        else 0xb5026f5aa96619e9)).toBitVec =
    c.toBitVec ^^^
      (let y := a.toBitVec &&& 0xffffffff80000000#64 ||| b.toBitVec &&& 0x7fffffff#64
       bif y[0] then y >>> 1 ^^^ 0xb5026f5aa96619e9#64 else y >>> 1) := by
  generalize hy : a &&& 0xffffffff80000000 ||| b &&& 0x7fffffff = y
  have : a.toBitVec &&& 0xffffffff80000000#64 ||| b.toBitVec &&& 0x7fffffff#64 = y.toBitVec := by
    rw [← hy]; simp
  simp only [this]
  by_cases h : y.toBitVec[0] <;> simp [h, and_one_eq_zero, BitVec.xor_assoc]

theorem toState_twist (s : MT19937_64) : s.twist.toState = s.toState.twist := by
  cases s with | mk data i =>
  have hm (j : Fin 312) : (data.map UInt64.toBitVec)[j] = data[j].toBitVec :=
    Vector.getElem_map _ j.isLt
  simp only [twist, toState, State.twist, uMask_eq, lMask_eq]
  simp only [mt19937_64]
  simp only [Vector.map_set, hm]
  rw [twist_word]
  rfl

private theorem temper_eq (x : UInt64) :
    (temper x).toBitVec = State.next.temper (cfg := mt19937_64) x.toBitVec := by
  simp only [temper, State.next.temper, mt19937_64]
  simp

theorem toBitVec_next_fst (s : MT19937_64) : s.next.1.toBitVec = s.toState.next.1 := by
  simp only [next, State.next, ← toState_twist, temper_eq]
  cases s with | mk data i =>
  simp [toState]

theorem toState_next_snd (s : MT19937_64) : s.next.2.toState = s.toState.next.2 := by
  simp only [next, State.next, toState_twist]

private theorem toState_init_loop (w : UInt64) (v : Array UInt64) (h : v.size ≤ 312) :
    (init.loop w v h).map UInt64.toBitVec =
      Config.init.loop mt19937_64 w.toBitVec (v.map UInt64.toBitVec) (by simpa using h) := by
  fun_induction init.loop w v h with
  | case1 w v h heq =>
    rw [Config.init.loop.eq_def]
    simp [heq]
  | case2 w v h hne v' w' ih =>
    rw [Config.init.loop.eq_def]
    rw [ih]
    simp [hne, w', v']
    congr 2
    rw [UInt64.toBitVec_ofNat', BitVec.ofNat_add]

theorem toState_init (seed : UInt64) : (init seed).toState = mt19937_64.init seed.toBitVec := by
  simp only [init, toState, Config.init, toState_init_loop]
  simp [Array.mkEmpty]

theorem toState_update (s : MT19937_64) (n : Nat) : (s.update n).toState = s.toState.update n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [update, State.update, ih, toState_twist]

@[simp] theorem toState_ofState (s : State mt19937_64) : (ofState s).toState = s := by
  cases s; simp [toState, ofState, Vector.map_map, Function.comp_def]

@[simp] theorem ofState_toState (s : MT19937_64) : ofState s.toState = s := by
  cases s; simp [toState, ofState, Vector.map_map, Function.comp_def]


end MT19937_64
