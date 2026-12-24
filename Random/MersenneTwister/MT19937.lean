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

For many outputs at once, `fold` and `fill` are several times faster than repeated calls to `next`:
whenever the state is at the start of a block, they twist the whole block in one tight loop and
then go through its tempered words. `fold_succ` and `fill_succ` prove that they agree with `next`.

Sample usage:
```
import Random.MersenneTwister.MT19937

open Random.MersenneTwister

#eval (MT19937.init 5489).next.1 -- 3499211612
#eval (MT19937_64.init 5489).next.1 -- 14514284786278117030
#eval ((MT19937.init 5489).fill 3).1 -- #[3499211612, 581869302, 3890346734]
```
-/

/-- Arithmetic on small `USize` values, which can't overflow. -/
local macro "usize_arith" : tactic =>
  `(tactic| (
    try simp only [USize.lt_iff_toNat_lt, USize.le_iff_toNat_le, USize.toNat_add,
      USize.toNat_sub, USize.toNat_ofNat] at *
    rcases System.Platform.numBits_eq with hb | hb <;> simp [hb] at * <;> omega))

namespace Random.MersenneTwister

/-- State of the standard 32-bit Mersenne Twister (MT19937) on `UInt32` words. -/
structure MT19937 where
  /-- Data for current state. -/
  data : Vector UInt32 624
  /-- Current data index. -/
  index : Fin 624

private theorem usize_toNat_lit {n : Nat} (h : n < 2 ^ 32) : (OfNat.ofNat n : USize).toNat = n :=
  USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le h USize.le_size)

private theorem usize_toNat_add_one {i : USize} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 32) :
    (i + 1).toNat = i.toNat + 1 := by
  usize_arith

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

/-- Twisting step for one word, given the word, the next word and the middle word. -/
@[inline] def mix (a b c : UInt32) : UInt32 :=
  let y := a &&& 0x80000000 ||| b &&& 0x7fffffff
  c ^^^ y >>> 1 ^^^ (if y &&& 1 == 0 then 0 else 0x9908b0df)

/-- Apply the twisting transformation to the given state. -/
@[inline] def twist : MT19937 → MT19937
  | ⟨data, i⟩ =>
    let i₁ : Fin 624 := if h : i.val + 1 < 624 then ⟨i.val + 1, h⟩ else 0
    let iₘ : Fin 624 :=
      if h : i.val < 227 then ⟨i.val + 397, by omega⟩ else ⟨i.val - 227, by omega⟩
    ⟨data.set i (mix data[i] data[i₁] data[iₘ]), i₁⟩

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
    (mix a b c).toBitVec =
    c.toBitVec ^^^
      (let y := a.toBitVec &&& 0x80000000#32 ||| b.toBitVec &&& 0x7fffffff#32
       bif y[0] then y >>> 1 ^^^ 0x9908b0df#32 else y >>> 1) := by
  simp only [mix]
  generalize hy : a &&& 0x80000000 ||| b &&& 0x7fffffff = y
  have : a.toBitVec &&& 0x80000000#32 ||| b.toBitVec &&& 0x7fffffff#32 = y.toBitVec := by
    rw [← hy]; simp
  simp only [this]
  by_cases h : y.toBitVec[0] <;> simp [h, and_one_eq_zero, BitVec.xor_assoc]

private theorem mid_eq (i : Fin 624) :
    (if h : i.val < 227 then (⟨i.val + 397, by omega⟩ : Fin 624)
      else ⟨i.val - 227, by omega⟩) =
      i + 397 := by
  split <;> ext <;> simp [Fin.val_add] <;> omega

theorem toState_twist (s : MT19937) : s.twist.toState = s.toState.twist := by
  cases s with | mk data i =>
  have hm (j : Fin 624) : (data.map UInt32.toBitVec)[j] = data[j].toBitVec :=
    Vector.getElem_map _ j.isLt
  simp only [twist, toState, State.twist, uMask_eq, lMask_eq, mid_eq]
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


/-! ### Bulk generation -/

/-- Twist all the words of a state at index `0` at once: the same as `update 624`. -/
def twistBlock (data : Vector UInt32 624) : Vector UInt32 624 :=
  let ⟨a, h⟩ := loopLo data.toArray data.size_toArray 0
  let ⟨a, h⟩ := loopHi a h 227 (by usize_arith)
  ⟨a.uset 623 (mix (a.uget 623 (by usize_arith)) (a.uget 0 (by usize_arith))
    (a.uget 396 (by usize_arith))) (by usize_arith), by simp [h]⟩
where
  /-- Twist the words from `i` to `226`, whose middle words are `397` words ahead. -/
  loopLo (a : Array UInt32) (h : a.size = 624) (i : USize) : { a : Array UInt32 // a.size = 624 } :=
    if hi : i < 227 then
      loopLo (a.uset i (mix (a.uget i (by usize_arith)) (a.uget (i + 1) (by usize_arith))
        (a.uget (i + 397) (by usize_arith))) (by usize_arith)) (by simp [h]) (i + 1)
    else ⟨a, h⟩
  termination_by 227 - i.toNat
  decreasing_by all_goals simp_wf; usize_arith
  /-- Twist the words from `i` to `622`, whose middle words are `227` words behind. -/
  loopHi (a : Array UInt32) (h : a.size = 624) (i : USize) (h₀ : 227 ≤ i.toNat) :
      { a : Array UInt32 // a.size = 624 } :=
    if hi : i < 623 then
      loopHi (a.uset i (mix (a.uget i (by usize_arith)) (a.uget (i + 1) (by usize_arith))
        (a.uget (i - 227) (by usize_arith))) (by usize_arith)) (by simp [h]) (i + 1)
        (by usize_arith)
    else ⟨a, h⟩
  termination_by 623 - i.toNat
  decreasing_by all_goals simp_wf; usize_arith

/-- Fold `f` over the tempered words of `data` from index `i` on. -/
@[specialize] def emit (f : β → UInt32 → β) (data : Vector UInt32 624) (i : USize) (b : β) : β :=
  if hi : i < 624 then emit f data (i + 1) (f b (temper (data.uget i (by usize_arith)))) else b
termination_by 624 - i.toNat
decreasing_by all_goals simp_wf; usize_arith

/--
Fold `f` over the next `n` outputs, starting from `init`, and return the result with the new
state. Whole blocks of 624 words are generated at once when possible, which is much faster than
`n` calls to `next`.
-/
@[specialize] def fold (s : MT19937) (n : Nat) (init : β) (f : β → UInt32 → β) : β × MT19937 :=
  if n = 0 then (init, s) else
  if s.index.val = 0 ∧ 624 ≤ n then
    let data := twistBlock s.data
    fold ⟨data, 0⟩ (n - 624) (emit f data 0 init) f
  else
    let (x, s) := s.next
    fold s (n - 1) (f init x) f
termination_by n
decreasing_by all_goals omega

/-- Generate the next `n` outputs and push them on to `out`, using `fold`. -/
@[inline] def fill (s : MT19937) (n : Nat) (out : Array UInt32 := .emptyWithCapacity n) :
    Array UInt32 × MT19937 :=
  s.fold n out Array.push


theorem twist_lo (d : Vector UInt32 624) (i : Nat) (hi : i < 227) :
    (⟨d, ⟨i, by omega⟩⟩ : MT19937).twist =
      ⟨d.set i (mix d[i] d[i+1] d[i+397]), ⟨i+1, by omega⟩⟩ := by
  have h1 : i + 1 < 624 := by omega
  simp [twist, mix, h1, hi]

theorem twist_hi (d : Vector UInt32 624) (i : Nat) (h₀ : 227 ≤ i) (hi : i < 623) :
    (⟨d, ⟨i, by omega⟩⟩ : MT19937).twist =
      ⟨d.set i (mix d[i] d[i+1] (d[i-227]'(by omega))), ⟨i+1, by omega⟩⟩ := by
  have h1 : i + 1 < 624 := by omega
  have h2 : ¬ i < 227 := by omega
  simp [twist, mix, h1, h2]

theorem twist_last (d : Vector UInt32 624) :
    (⟨d, ⟨623, by omega⟩⟩ : MT19937).twist =
      ⟨d.set 623 (mix d[623] d[0] d[396]), ⟨0, by omega⟩⟩ := by
  simp [twist, mix]
  rfl


private theorem loopLo_eq (a : Array UInt32) (h : a.size = 624) (i : USize) (hi : i.toNat ≤ 227) :
    (twistBlock.loopLo a h i).1 =
      ((⟨⟨a, h⟩, ⟨i.toNat, by omega⟩⟩ : MT19937).update (227 - i.toNat)).data.toArray
    := by
  fun_induction twistBlock.loopLo a h i with
  | case1 a h i hlt ih =>
    have hlt' : i.toNat < 227 := by
      have := USize.lt_iff_toNat_lt.mp hlt
      rcases System.Platform.numBits_eq with hb | hb <;> simp at this <;> omega
    have h1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one hlt' (by omega)
    have h397 : (i + 397).toNat = i.toNat + 397 := by
      simp only [USize.toNat_add, USize.toNat_ofNat]
      rcases System.Platform.numBits_eq with hb | hb <;> simp [hb] <;> omega
    rw [ih (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, 227 - i.toNat = k + 1 := ⟨226 - i.toNat, by omega⟩
    rw [hk, update]
    rw [twist_lo _ _ hlt']
    simp only [h1]
    have : 227 - (i.toNat + 1) = k := by omega
    simp only [this]
    congr <;> simp [Array.uget, h1, h397]
  | case2 a h i hge =>
    have : 227 - i.toNat = 0 := by usize_arith
    simp [this, update]


private theorem loopHi_eq (a : Array UInt32) (h : a.size = 624) (i : USize) (h₀ : 227 ≤ i.toNat)
    (hi : i.toNat ≤ 623) :
    (twistBlock.loopHi a h i h₀).1 =
      ((⟨⟨a, h⟩, ⟨i.toNat, by omega⟩⟩ : MT19937).update (623 - i.toNat)).data.toArray
    := by
  fun_induction twistBlock.loopHi a h i h₀ with
  | case1 a h i h₀ hlt ih =>
    have hlt' : i.toNat < 623 := by
      have := USize.lt_iff_toNat_lt.mp hlt
      rcases System.Platform.numBits_eq with hb | hb <;> simp at this <;> omega
    have h1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one hlt' (by omega)
    have h227 : (i - 227).toNat = i.toNat - 227 := by
      simp only [USize.toNat_sub, USize.toNat_ofNat]
      rcases System.Platform.numBits_eq with hb | hb <;> simp [hb] <;> omega
    rw [ih (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, 623 - i.toNat = k + 1 := ⟨622 - i.toNat, by omega⟩
    rw [hk, update]
    rw [twist_hi _ _ h₀ hlt']
    simp only [h1]
    have : 623 - (i.toNat + 1) = k := by omega
    simp only [this, Array.uset, Array.uget, h1, h227]
    rfl
  | case2 a h i h₀ hge =>
    have : 623 - i.toNat = 0 := by
      have := mt USize.lt_iff_toNat_lt.mpr hge
      rcases System.Platform.numBits_eq with hb | hb <;> simp at this <;> omega
    simp [this, update]

theorem update_add (s : MT19937) (m n : Nat) : s.update (m + n) = (s.update m).update n := by
  induction m generalizing s with
  | zero => simp [update]
  | succ m ih => rw [Nat.add_right_comm, update, update, ih]

theorem index_update (s : MT19937) (k : Nat) (h : s.index.val + k < 624) :
    (s.update k).index.val = s.index.val + k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [update, ih _ (by cases s; simp [twist]; split <;> simp_all <;> omega)]
    cases s with | mk d i => simp [twist]; split <;> simp_all <;> omega

theorem twistBlock_eq (d : Vector UInt32 624) :
    twistBlock d = ((⟨d, 0⟩ : MT19937).update 624).data := by
  show twistBlock d = ((⟨d, 0⟩ : MT19937).update (227 + 396 + 1)).data
  rw [update_add, update_add]
  generalize hs1 : (⟨d, 0⟩ : MT19937).update 227 = s1
  generalize hs2 : s1.update 396 = s2
  have i1 : s1.index.val = 227 := by rw [← hs1, index_update] <;> simp
  have i2 : s2.index.val = 623 := by rw [← hs2, index_update] <;> simp [i1]
  have l1 : (twistBlock.loopLo d.toArray d.size_toArray 0).1 = s1.data.toArray := by
    rw [loopLo_eq _ _ _ (by simp), ← hs1]; simp
  obtain ⟨d1, j1⟩ := s1
  obtain ⟨j1, hj1⟩ := j1
  simp only at i1; subst i1
  have l2 (h) : (twistBlock.loopHi d1.toArray h 227 (by simp)).1 = s2.data.toArray := by
    rw [loopHi_eq _ _ _ _ (by simp), ← hs2]; simp
  obtain ⟨d2, j2⟩ := s2
  obtain ⟨j2, hj2⟩ := j2
  simp only at i2; subst i2
  unfold twistBlock
  split
  next a h e1 =>
  have ea : a = d1.toArray := by rw [← l1, e1]
  subst ea
  split
  next a h' e2 =>
  have ea : a = d2.toArray := by rw [← l2 h, e2]
  subst ea
  rw [update, update, twist_last]
  simp only [Array.uset, Array.uget, usize_toNat_lit (n := 623) (by decide),
    usize_toNat_lit (n := 0) (by decide), usize_toNat_lit (n := 396) (by decide)]
  rfl


theorem twist_data (s : MT19937) : s.twist.data = s.data.set s.index (mix s.data[s.index]
    s.data[if h : s.index.val + 1 < 624 then (⟨s.index.val + 1, h⟩ : Fin 624) else 0]
    s.data[if h : s.index.val < 227 then (⟨s.index.val + 397, by omega⟩ : Fin 624)
      else ⟨s.index.val - 227, by omega⟩]) := by
  cases s; rfl

theorem index_update_624 (s : MT19937) (h0 : s.index.val = 0) :
    (s.update 624).index.val = 0 := by
  rw [show s.update 624 = (s.update 623).update 1 from update_add s 623 1]
  have h := index_update s 623 (by omega)
  generalize s.update 623 = s' at h ⊢
  obtain ⟨d', ⟨j, hj⟩⟩ := s'
  simp only [h0] at h; subst h
  rw [update, update, twist_last]

private theorem eq_mk_zero (s : MT19937) (h : s.index.val = 0) : s = ⟨s.data, 0⟩ := by
  cases s; simp only [MT19937.mk.injEq, true_and]; exact Fin.ext h

theorem getElem_update_of_lt (s : MT19937) (t k : Nat) (hk : k < s.index.val)
    (ht : s.index.val + t ≤ 624) : (s.update t).data[k] = s.data[k] := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have hne : s.index.val ≠ k := by omega
    have htw : s.twist.data[k] = s.data[k] := by
      rw [twist_data, Vector.getElem_set_ne _ _ hne]
    rw [update]
    cases t with
    | zero => exact htw
    | succ t =>
      have hi : s.index.val + 1 < 624 := by omega
      have hti : s.twist.index.val = s.index.val + 1 := by
        cases s; simp [twist, hi]
      rw [ih _ (by omega) (by omega), htw]

/-- Reference for `fold`: generate `n` outputs one at a time with `next`. -/
private def fillRef (f : β → UInt32 → β) (s : MT19937) : Nat → β → β × MT19937
  | 0, out => (out, s)
  | n + 1, out => fillRef f s.next.2 n (f out s.next.1)

private theorem fillRef_add (f : β → UInt32 → β) (s : MT19937) (m n : Nat) (out : β) :
    fillRef f s (m + n) out = fillRef f (fillRef f s m out).2 n (fillRef f s m out).1 := by
  induction m generalizing s out with
  | zero => simp [fillRef]
  | succ m ih => rw [Nat.add_right_comm, fillRef, fillRef, ih]

private theorem fillRef_block (f : β → UInt32 → β) (s : MT19937) (h0 : s.index.val = 0) (i : USize)
    (hi : i.toNat ≤ 624) (out : β) :
    fillRef f (s.update i.toNat) (624 - i.toNat) out =
      (emit f (s.update 624).data i out, ⟨(s.update 624).data, 0⟩) := by
  generalize hD : (s.update 624).data = D
  fun_induction emit f D i out with
  | case1 i out hlt ih =>
    have hlt' : i.toNat < 624 := by
      have := USize.lt_iff_toNat_lt.mp hlt
      rcases System.Platform.numBits_eq with hb | hb <;> simp at this <;> omega
    have h1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one hlt' (by omega)
    rw [← ih (by omega), h1]
    obtain ⟨k, hk⟩ : ∃ k, 624 - i.toNat = k + 1 := ⟨623 - i.toNat, by omega⟩
    rw [hk, fillRef]
    have e : (s.update i.toNat).twist = s.update (i.toNat + 1) := by
      rw [update_add]; rfl
    have hidx : (s.update i.toNat).index.val = i.toNat := by
      rw [index_update] <;> omega
    have hx : (s.update i.toNat).next.1 = temper (D.uget i (by omega)) := by
      simp only [next]
      apply congrArg temper
      rw [e]
      simp only [Fin.getElem_fin, hidx, Vector.uget, Array.uget]
      rw [← hD]
      by_cases hlast : i.toNat + 1 = 624
      · rw [show s.update (i.toNat + 1) = s.update 624 from congrArg (s.update ·) hlast,
          Vector.getElem_toArray]
      · have hsplit : s.update 624 = (s.update (i.toNat + 1)).update (623 - i.toNat) := by
          rw [← update_add]; exact congrArg (s.update ·) (by omega)
        rw [hsplit]
        show _ = ((s.update (i.toNat + 1)).update (623 - i.toNat)).data[i.toNat]
        rw [getElem_update_of_lt (s.update (i.toNat + 1)) (623 - i.toNat) i.toNat]
        · rw [index_update] <;> omega
        · rw [index_update] <;> omega
    have : 624 - (i.toNat + 1) = k := by omega
    rw [show (s.update i.toNat).next.2 = s.update (i.toNat + 1) from e, hx, this]
  | case2 i out hge =>
    have : i.toNat = 624 := by
      have := mt USize.lt_iff_toNat_lt.mpr hge
      rcases System.Platform.numBits_eq with hb | hb <;> simp at this <;> omega
    rw [this, Nat.sub_self, fillRef, ← hD]
    have := eq_mk_zero (s.update 624) (index_update_624 s h0)
    exact congrArg (Prod.mk out) this

private theorem fold_eq_fillRef (s : MT19937) (n : Nat) (out : β) (f : β → UInt32 → β) :
    s.fold n out f = fillRef f s n out := by
  fun_induction fold s n out f with
  | case1 s out => simp [fillRef]
  | case2 s n out hn hb data ih =>
    rw [ih]
    obtain ⟨n', rfl⟩ : ∃ n', n = 624 + n' := ⟨n - 624, by omega⟩
    rw [fillRef_add]
    have hblk := fillRef_block f s hb.1 0 (by simp) out
    simp only [USize.toNat_zero, Nat.sub_zero] at hblk
    rw [show s.update 0 = s from rfl] at hblk
    rw [hblk]
    have hd : data = (s.update 624).data := by
      show twistBlock s.data = _
      rw [twistBlock_eq]; exact congrArg (fun s => (s.update 624).data) (eq_mk_zero s hb.1).symm
    rw [hd, Nat.add_sub_cancel_left]
  | case3 s n out hn hb x s' hx ih =>
    rw [ih]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [fillRef]
    simp_all

@[simp] theorem fold_zero (s : MT19937) (init : β) (f : β → UInt32 → β) :
    s.fold 0 init f = (init, s) := by
  rw [fold_eq_fillRef, fillRef]

theorem fold_succ (s : MT19937) (n : Nat) (init : β) (f : β → UInt32 → β) :
    s.fold (n + 1) init f = s.next.2.fold n (f init s.next.1) f := by
  rw [fold_eq_fillRef, fold_eq_fillRef, fillRef]

@[simp] theorem fill_zero (s : MT19937) (out : Array UInt32) : s.fill 0 out = (out, s) :=
  fold_zero ..

theorem fill_succ (s : MT19937) (n : Nat) (out : Array UInt32) :
    s.fill (n + 1) out = s.next.2.fill n (out.push s.next.1) :=
  fold_succ ..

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

/-- Twisting step for one word, given the word, the next word and the middle word. -/
@[inline] def mix (a b c : UInt64) : UInt64 :=
  let y := a &&& 0xffffffff80000000 ||| b &&& 0x7fffffff
  c ^^^ y >>> 1 ^^^ (if y &&& 1 == 0 then 0 else 0xb5026f5aa96619e9)

/-- Apply the twisting transformation to the given state. -/
@[inline] def twist : MT19937_64 → MT19937_64
  | ⟨data, i⟩ =>
    let i₁ : Fin 312 := if h : i.val + 1 < 312 then ⟨i.val + 1, h⟩ else 0
    let iₘ : Fin 312 :=
      if h : i.val < 156 then ⟨i.val + 156, by omega⟩ else ⟨i.val - 156, by omega⟩
    ⟨data.set i (mix data[i] data[i₁] data[iₘ]), i₁⟩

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
    (mix a b c).toBitVec =
    c.toBitVec ^^^
      (let y := a.toBitVec &&& 0xffffffff80000000#64 ||| b.toBitVec &&& 0x7fffffff#64
       bif y[0] then y >>> 1 ^^^ 0xb5026f5aa96619e9#64 else y >>> 1) := by
  simp only [mix]
  generalize hy : a &&& 0xffffffff80000000 ||| b &&& 0x7fffffff = y
  have : a.toBitVec &&& 0xffffffff80000000#64 ||| b.toBitVec &&& 0x7fffffff#64 = y.toBitVec := by
    rw [← hy]; simp
  simp only [this]
  by_cases h : y.toBitVec[0] <;> simp [h, and_one_eq_zero, BitVec.xor_assoc]

private theorem mid_eq (i : Fin 312) :
    (if h : i.val < 156 then (⟨i.val + 156, by omega⟩ : Fin 312)
      else ⟨i.val - 156, by omega⟩) =
      i + 156 := by
  split <;> ext <;> simp [Fin.val_add] <;> omega

theorem toState_twist (s : MT19937_64) : s.twist.toState = s.toState.twist := by
  cases s with | mk data i =>
  have hm (j : Fin 312) : (data.map UInt64.toBitVec)[j] = data[j].toBitVec :=
    Vector.getElem_map _ j.isLt
  simp only [twist, toState, State.twist, uMask_eq, lMask_eq, mid_eq]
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


/-! ### Bulk generation -/

/-- Twist all the words of a state at index `0` at once: the same as `update 312`. -/
def twistBlock (data : Vector UInt64 312) : Vector UInt64 312 :=
  let ⟨a, h⟩ := loopLo data.toArray data.size_toArray 0
  let ⟨a, h⟩ := loopHi a h 156 (by usize_arith)
  ⟨a.uset 311 (mix (a.uget 311 (by usize_arith)) (a.uget 0 (by usize_arith))
    (a.uget 155 (by usize_arith))) (by usize_arith), by simp [h]⟩
where
  /-- Twist the words from `i` to `155`, whose middle words are `156` words ahead. -/
  loopLo (a : Array UInt64) (h : a.size = 312) (i : USize) : { a : Array UInt64 // a.size = 312 } :=
    if hi : i < 156 then
      loopLo (a.uset i (mix (a.uget i (by usize_arith)) (a.uget (i + 1) (by usize_arith))
        (a.uget (i + 156) (by usize_arith))) (by usize_arith)) (by simp [h]) (i + 1)
    else ⟨a, h⟩
  termination_by 156 - i.toNat
  decreasing_by all_goals simp_wf; usize_arith
  /-- Twist the words from `i` to `310`, whose middle words are `156` words behind. -/
  loopHi (a : Array UInt64) (h : a.size = 312) (i : USize) (h₀ : 156 ≤ i.toNat) :
      { a : Array UInt64 // a.size = 312 } :=
    if hi : i < 311 then
      loopHi (a.uset i (mix (a.uget i (by usize_arith)) (a.uget (i + 1) (by usize_arith))
        (a.uget (i - 156) (by usize_arith))) (by usize_arith)) (by simp [h]) (i + 1)
        (by usize_arith)
    else ⟨a, h⟩
  termination_by 311 - i.toNat
  decreasing_by all_goals simp_wf; usize_arith

/-- Fold `f` over the tempered words of `data` from index `i` on. -/
@[specialize] def emit (f : β → UInt64 → β) (data : Vector UInt64 312) (i : USize) (b : β) : β :=
  if hi : i < 312 then emit f data (i + 1) (f b (temper (data.uget i (by usize_arith)))) else b
termination_by 312 - i.toNat
decreasing_by all_goals simp_wf; usize_arith

/--
Fold `f` over the next `n` outputs, starting from `init`, and return the result with the new
state. Whole blocks of 312 words are generated at once when possible, which is much faster than
`n` calls to `next`.
-/
@[specialize] def fold (s : MT19937_64) (n : Nat) (init : β) (f : β → UInt64 → β) : β × MT19937_64 :=
  if n = 0 then (init, s) else
  if s.index.val = 0 ∧ 312 ≤ n then
    let data := twistBlock s.data
    fold ⟨data, 0⟩ (n - 312) (emit f data 0 init) f
  else
    let (x, s) := s.next
    fold s (n - 1) (f init x) f
termination_by n
decreasing_by all_goals omega

/-- Generate the next `n` outputs and push them on to `out`, using `fold`. -/
@[inline] def fill (s : MT19937_64) (n : Nat) (out : Array UInt64 := .emptyWithCapacity n) :
    Array UInt64 × MT19937_64 :=
  s.fold n out Array.push


theorem twist_lo (d : Vector UInt64 312) (i : Nat) (hi : i < 156) :
    (⟨d, ⟨i, by omega⟩⟩ : MT19937_64).twist =
      ⟨d.set i (mix d[i] d[i+1] d[i+156]), ⟨i+1, by omega⟩⟩ := by
  have h1 : i + 1 < 312 := by omega
  simp [twist, mix, h1, hi]

theorem twist_hi (d : Vector UInt64 312) (i : Nat) (h₀ : 156 ≤ i) (hi : i < 311) :
    (⟨d, ⟨i, by omega⟩⟩ : MT19937_64).twist =
      ⟨d.set i (mix d[i] d[i+1] (d[i-156]'(by omega))), ⟨i+1, by omega⟩⟩ := by
  have h1 : i + 1 < 312 := by omega
  have h2 : ¬ i < 156 := by omega
  simp [twist, mix, h1, h2]

theorem twist_last (d : Vector UInt64 312) :
    (⟨d, ⟨311, by omega⟩⟩ : MT19937_64).twist =
      ⟨d.set 311 (mix d[311] d[0] d[155]), ⟨0, by omega⟩⟩ := by
  simp [twist, mix]
  rfl


private theorem loopLo_eq (a : Array UInt64) (h : a.size = 312) (i : USize) (hi : i.toNat ≤ 156) :
    (twistBlock.loopLo a h i).1 =
      ((⟨⟨a, h⟩, ⟨i.toNat, by omega⟩⟩ : MT19937_64).update (156 - i.toNat)).data.toArray
    := by
  fun_induction twistBlock.loopLo a h i with
  | case1 a h i hlt ih =>
    have hlt' : i.toNat < 156 := by
      have := USize.lt_iff_toNat_lt.mp hlt
      rcases System.Platform.numBits_eq with hb | hb <;> simp at this <;> omega
    have h1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one hlt' (by omega)
    have h156 : (i + 156).toNat = i.toNat + 156 := by
      simp only [USize.toNat_add, USize.toNat_ofNat]
      rcases System.Platform.numBits_eq with hb | hb <;> simp [hb] <;> omega
    rw [ih (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, 156 - i.toNat = k + 1 := ⟨155 - i.toNat, by omega⟩
    rw [hk, update]
    rw [twist_lo _ _ hlt']
    simp only [h1]
    have : 156 - (i.toNat + 1) = k := by omega
    simp only [this]
    congr <;> simp [Array.uget, h1, h156]
  | case2 a h i hge =>
    have : 156 - i.toNat = 0 := by usize_arith
    simp [this, update]


private theorem loopHi_eq (a : Array UInt64) (h : a.size = 312) (i : USize) (h₀ : 156 ≤ i.toNat)
    (hi : i.toNat ≤ 311) :
    (twistBlock.loopHi a h i h₀).1 =
      ((⟨⟨a, h⟩, ⟨i.toNat, by omega⟩⟩ : MT19937_64).update (311 - i.toNat)).data.toArray
    := by
  fun_induction twistBlock.loopHi a h i h₀ with
  | case1 a h i h₀ hlt ih =>
    have hlt' : i.toNat < 311 := by
      have := USize.lt_iff_toNat_lt.mp hlt
      rcases System.Platform.numBits_eq with hb | hb <;> simp at this <;> omega
    have h1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one hlt' (by omega)
    have h156 : (i - 156).toNat = i.toNat - 156 := by
      simp only [USize.toNat_sub, USize.toNat_ofNat]
      rcases System.Platform.numBits_eq with hb | hb <;> simp [hb] <;> omega
    rw [ih (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, 311 - i.toNat = k + 1 := ⟨310 - i.toNat, by omega⟩
    rw [hk, update]
    rw [twist_hi _ _ h₀ hlt']
    simp only [h1]
    have : 311 - (i.toNat + 1) = k := by omega
    simp only [this, Array.uset, Array.uget, h1, h156]
    rfl
  | case2 a h i h₀ hge =>
    have : 311 - i.toNat = 0 := by
      have := mt USize.lt_iff_toNat_lt.mpr hge
      rcases System.Platform.numBits_eq with hb | hb <;> simp at this <;> omega
    simp [this, update]

theorem update_add (s : MT19937_64) (m n : Nat) : s.update (m + n) = (s.update m).update n := by
  induction m generalizing s with
  | zero => simp [update]
  | succ m ih => rw [Nat.add_right_comm, update, update, ih]

theorem index_update (s : MT19937_64) (k : Nat) (h : s.index.val + k < 312) :
    (s.update k).index.val = s.index.val + k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [update, ih _ (by cases s; simp [twist]; split <;> simp_all <;> omega)]
    cases s with | mk d i => simp [twist]; split <;> simp_all <;> omega

theorem twistBlock_eq (d : Vector UInt64 312) :
    twistBlock d = ((⟨d, 0⟩ : MT19937_64).update 312).data := by
  show twistBlock d = ((⟨d, 0⟩ : MT19937_64).update (156 + 155 + 1)).data
  rw [update_add, update_add]
  generalize hs1 : (⟨d, 0⟩ : MT19937_64).update 156 = s1
  generalize hs2 : s1.update 155 = s2
  have i1 : s1.index.val = 156 := by rw [← hs1, index_update] <;> simp
  have i2 : s2.index.val = 311 := by rw [← hs2, index_update] <;> simp [i1]
  have l1 : (twistBlock.loopLo d.toArray d.size_toArray 0).1 = s1.data.toArray := by
    rw [loopLo_eq _ _ _ (by simp), ← hs1]; simp
  obtain ⟨d1, j1⟩ := s1
  obtain ⟨j1, hj1⟩ := j1
  simp only at i1; subst i1
  have l2 (h) : (twistBlock.loopHi d1.toArray h 156 (by simp)).1 = s2.data.toArray := by
    rw [loopHi_eq _ _ _ _ (by simp), ← hs2]; simp
  obtain ⟨d2, j2⟩ := s2
  obtain ⟨j2, hj2⟩ := j2
  simp only at i2; subst i2
  unfold twistBlock
  split
  next a h e1 =>
  have ea : a = d1.toArray := by rw [← l1, e1]
  subst ea
  split
  next a h' e2 =>
  have ea : a = d2.toArray := by rw [← l2 h, e2]
  subst ea
  rw [update, update, twist_last]
  simp only [Array.uset, Array.uget, usize_toNat_lit (n := 311) (by decide),
    usize_toNat_lit (n := 0) (by decide), usize_toNat_lit (n := 155) (by decide)]
  rfl


theorem twist_data (s : MT19937_64) : s.twist.data = s.data.set s.index (mix s.data[s.index]
    s.data[if h : s.index.val + 1 < 312 then (⟨s.index.val + 1, h⟩ : Fin 312) else 0]
    s.data[if h : s.index.val < 156 then (⟨s.index.val + 156, by omega⟩ : Fin 312)
      else ⟨s.index.val - 156, by omega⟩]) := by
  cases s; rfl

theorem index_update_312 (s : MT19937_64) (h0 : s.index.val = 0) :
    (s.update 312).index.val = 0 := by
  rw [show s.update 312 = (s.update 311).update 1 from update_add s 311 1]
  have h := index_update s 311 (by omega)
  generalize s.update 311 = s' at h ⊢
  obtain ⟨d', ⟨j, hj⟩⟩ := s'
  simp only [h0] at h; subst h
  rw [update, update, twist_last]

private theorem eq_mk_zero (s : MT19937_64) (h : s.index.val = 0) : s = ⟨s.data, 0⟩ := by
  cases s; simp only [MT19937_64.mk.injEq, true_and]; exact Fin.ext h

theorem getElem_update_of_lt (s : MT19937_64) (t k : Nat) (hk : k < s.index.val)
    (ht : s.index.val + t ≤ 312) : (s.update t).data[k] = s.data[k] := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have hne : s.index.val ≠ k := by omega
    have htw : s.twist.data[k] = s.data[k] := by
      rw [twist_data, Vector.getElem_set_ne _ _ hne]
    rw [update]
    cases t with
    | zero => exact htw
    | succ t =>
      have hi : s.index.val + 1 < 312 := by omega
      have hti : s.twist.index.val = s.index.val + 1 := by
        cases s; simp [twist, hi]
      rw [ih _ (by omega) (by omega), htw]

/-- Reference for `fold`: generate `n` outputs one at a time with `next`. -/
private def fillRef (f : β → UInt64 → β) (s : MT19937_64) : Nat → β → β × MT19937_64
  | 0, out => (out, s)
  | n + 1, out => fillRef f s.next.2 n (f out s.next.1)

private theorem fillRef_add (f : β → UInt64 → β) (s : MT19937_64) (m n : Nat) (out : β) :
    fillRef f s (m + n) out = fillRef f (fillRef f s m out).2 n (fillRef f s m out).1 := by
  induction m generalizing s out with
  | zero => simp [fillRef]
  | succ m ih => rw [Nat.add_right_comm, fillRef, fillRef, ih]

private theorem fillRef_block (f : β → UInt64 → β) (s : MT19937_64) (h0 : s.index.val = 0) (i : USize)
    (hi : i.toNat ≤ 312) (out : β) :
    fillRef f (s.update i.toNat) (312 - i.toNat) out =
      (emit f (s.update 312).data i out, ⟨(s.update 312).data, 0⟩) := by
  generalize hD : (s.update 312).data = D
  fun_induction emit f D i out with
  | case1 i out hlt ih =>
    have hlt' : i.toNat < 312 := by
      have := USize.lt_iff_toNat_lt.mp hlt
      rcases System.Platform.numBits_eq with hb | hb <;> simp at this <;> omega
    have h1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one hlt' (by omega)
    rw [← ih (by omega), h1]
    obtain ⟨k, hk⟩ : ∃ k, 312 - i.toNat = k + 1 := ⟨311 - i.toNat, by omega⟩
    rw [hk, fillRef]
    have e : (s.update i.toNat).twist = s.update (i.toNat + 1) := by
      rw [update_add]; rfl
    have hidx : (s.update i.toNat).index.val = i.toNat := by
      rw [index_update] <;> omega
    have hx : (s.update i.toNat).next.1 = temper (D.uget i (by omega)) := by
      simp only [next]
      apply congrArg temper
      rw [e]
      simp only [Fin.getElem_fin, hidx, Vector.uget, Array.uget]
      rw [← hD]
      by_cases hlast : i.toNat + 1 = 312
      · rw [show s.update (i.toNat + 1) = s.update 312 from congrArg (s.update ·) hlast,
          Vector.getElem_toArray]
      · have hsplit : s.update 312 = (s.update (i.toNat + 1)).update (311 - i.toNat) := by
          rw [← update_add]; exact congrArg (s.update ·) (by omega)
        rw [hsplit]
        show _ = ((s.update (i.toNat + 1)).update (311 - i.toNat)).data[i.toNat]
        rw [getElem_update_of_lt (s.update (i.toNat + 1)) (311 - i.toNat) i.toNat]
        · rw [index_update] <;> omega
        · rw [index_update] <;> omega
    have : 312 - (i.toNat + 1) = k := by omega
    rw [show (s.update i.toNat).next.2 = s.update (i.toNat + 1) from e, hx, this]
  | case2 i out hge =>
    have : i.toNat = 312 := by
      have := mt USize.lt_iff_toNat_lt.mpr hge
      rcases System.Platform.numBits_eq with hb | hb <;> simp at this <;> omega
    rw [this, Nat.sub_self, fillRef, ← hD]
    have := eq_mk_zero (s.update 312) (index_update_312 s h0)
    exact congrArg (Prod.mk out) this

private theorem fold_eq_fillRef (s : MT19937_64) (n : Nat) (out : β) (f : β → UInt64 → β) :
    s.fold n out f = fillRef f s n out := by
  fun_induction fold s n out f with
  | case1 s out => simp [fillRef]
  | case2 s n out hn hb data ih =>
    rw [ih]
    obtain ⟨n', rfl⟩ : ∃ n', n = 312 + n' := ⟨n - 312, by omega⟩
    rw [fillRef_add]
    have hblk := fillRef_block f s hb.1 0 (by simp) out
    simp only [USize.toNat_zero, Nat.sub_zero] at hblk
    rw [show s.update 0 = s from rfl] at hblk
    rw [hblk]
    have hd : data = (s.update 312).data := by
      show twistBlock s.data = _
      rw [twistBlock_eq]; exact congrArg (fun s => (s.update 312).data) (eq_mk_zero s hb.1).symm
    rw [hd, Nat.add_sub_cancel_left]
  | case3 s n out hn hb x s' hx ih =>
    rw [ih]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [fillRef]
    simp_all

@[simp] theorem fold_zero (s : MT19937_64) (init : β) (f : β → UInt64 → β) :
    s.fold 0 init f = (init, s) := by
  rw [fold_eq_fillRef, fillRef]

theorem fold_succ (s : MT19937_64) (n : Nat) (init : β) (f : β → UInt64 → β) :
    s.fold (n + 1) init f = s.next.2.fold n (f init s.next.1) f := by
  rw [fold_eq_fillRef, fold_eq_fillRef, fillRef]

@[simp] theorem fill_zero (s : MT19937_64) (out : Array UInt64) : s.fill 0 out = (out, s) :=
  fold_zero ..

theorem fill_succ (s : MT19937_64) (n : Nat) (out : Array UInt64) :
    s.fill (n + 1) out = s.next.2.fill n (out.push s.next.1) :=
  fold_succ ..

end MT19937_64
