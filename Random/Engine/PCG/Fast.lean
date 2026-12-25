/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.PCG
import Std.Tactic.BVDecide

public section

/-! # PCG generators on fixed-width words

Implementations of the PCG generators `pcg32`, `pcg64` (and `pcg64_mcg`, with increment `0`) and
`pcg64_dxsm` on `UInt64` words, with 128-bit words as pairs of `UInt64` words. `PCG32`, `PCG64`
and `PCG64DXSM` produce the same outputs as the generic implementation in `Random.Engine.PCG`, but
are much faster since they avoid `BitVec` arithmetic. Both `Std.Stream` and `Random.Engine`
interfaces are provided, as well as conversions to and from the generic states.

The agreement with the generic implementation is proved: `toState` commutes with `next` and
`update`, and the outputs of `next` agree after `toBitVec`.

Sample usage:
```
import Random.Engine.PCG.Fast

open Random.PCG

#eval (PCG32.seed 42 54).next.1 -- 2707161783
```
-/

namespace Random.PCG

/-- Unsigned 128-bit words, as a high and a low 64-bit word. -/
structure U128 where
  /-- The high 64 bits. -/
  hi : UInt64
  /-- The low 64 bits. -/
  lo : UInt64
deriving Inhabited, BEq, Repr

namespace U128

/-- The word `n % 2 ^ 128`. -/
@[expose] def ofNat (n : Nat) : U128 := ⟨(n / 2 ^ 64).toUInt64, n.toUInt64⟩

/-- The value of the word. -/
@[expose] def toNat (x : U128) : Nat := x.hi.toNat * 2 ^ 64 + x.lo.toNat

/-- The word as a bit vector. -/
@[expose] def toBitVec (x : U128) : BitVec 128 := x.hi.toBitVec ++ x.lo.toBitVec

/-- Sum modulo `2 ^ 128`. -/
@[inline, expose] protected def add (x y : U128) : U128 :=
  let lo := x.lo + y.lo
  ⟨x.hi + y.hi + (if lo < y.lo then 1 else 0), lo⟩

/-- Product modulo `2 ^ 128`. -/
@[inline, expose] protected def mul (x y : U128) : U128 :=
  ⟨UInt64.mulHi x.lo y.lo + x.hi * y.lo + x.lo * y.hi, x.lo * y.lo⟩

/-- Product with a 64-bit word modulo `2 ^ 128`. -/
@[inline, expose] def mul64 (x : U128) (y : UInt64) : U128 :=
  ⟨UInt64.mulHi x.lo y + x.hi * y, x.lo * y⟩

theorem toNat_lt (x : U128) : x.toNat < 2 ^ 128 := by
  have := x.hi.toNat_lt; have := x.lo.toNat_lt; simp only [toNat]; lia

theorem toNat_toBitVec (x : U128) : x.toBitVec.toNat = x.toNat := by
  have := x.lo.toNat_lt
  simp only [toBitVec, toNat, BitVec.toNat_append, UInt64.toNat_toBitVec]
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt this]

theorem toNat_inj {x y : U128} : x.toNat = y.toNat ↔ x = y := by
  constructor
  · intro h
    have := x.hi.toNat_lt; have := x.lo.toNat_lt; have := y.hi.toNat_lt; have := y.lo.toNat_lt
    simp only [toNat] at h
    have h1 : x.hi.toNat = y.hi.toNat := by lia
    have h2 : x.lo.toNat = y.lo.toNat := by lia
    cases x; cases y; simp_all [UInt64.toNat_inj]
  · rintro rfl; rfl

theorem toBitVec_inj {x y : U128} : x.toBitVec = y.toBitVec ↔ x = y := by
  rw [← toNat_inj, ← toNat_toBitVec, ← toNat_toBitVec, BitVec.toNat_inj]

theorem toNat_add (x y : U128) : (x.add y).toNat = (x.toNat + y.toNat) % 2 ^ 128 := by
  have := x.hi.toNat_lt; have := x.lo.toNat_lt; have := y.hi.toNat_lt; have := y.lo.toNat_lt
  simp only [U128.add, toNat]
  split <;> rename_i h <;> simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h ⊢ <;>
    simp <;> lia

theorem toNat_mul (x y : U128) : (x.mul y).toNat = x.toNat * y.toNat % 2 ^ 128 := by
  have hm := UInt64.toNat_mulHi_mul_add x.lo y.lo
  have := (UInt64.mulHi x.lo y.lo).toNat_lt; have := (x.lo * y.lo).toNat_lt
  simp only [U128.mul, toNat, UInt64.toNat_add, UInt64.toNat_mul]
  generalize x.hi.toNat = A at *; generalize x.lo.toNat = a at *
  generalize y.hi.toNat = B at *; generalize y.lo.toNat = b at *
  generalize (UInt64.mulHi x.lo y.lo).toNat = mh at *
  generalize (x.lo * y.lo).toNat = ml at *
  rw [show (A * 2 ^ 64 + a) * (B * 2 ^ 64 + b) =
    A * B * 2 ^ 128 + (A * b + a * B) * 2 ^ 64 + a * b by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]; lia]
  rw [← hm]
  generalize A * B = AB; generalize A * b = Ab; generalize a * B = aB
  lia

theorem toNat_mul64 (x : U128) (y : UInt64) : (x.mul64 y).toNat = x.toNat * y.toNat % 2 ^ 128 := by
  have hm := UInt64.toNat_mulHi_mul_add x.lo y
  have := (UInt64.mulHi x.lo y).toNat_lt; have := (x.lo * y).toNat_lt
  simp only [U128.mul64, toNat, UInt64.toNat_add, UInt64.toNat_mul]
  generalize x.hi.toNat = A at *; generalize x.lo.toNat = a at *
  generalize y.toNat = b at *
  generalize (UInt64.mulHi x.lo y).toNat = mh at *
  generalize (x.lo * y).toNat = ml at *
  rw [show (A * 2 ^ 64 + a) * b = A * b * 2 ^ 64 + a * b by rw [Nat.add_mul, Nat.mul_right_comm]]
  rw [← hm]
  generalize A * b = Ab
  lia

end U128

@[simp] theorem pcg32_rotBits : pcg32.rotBits = 5 := by decide

@[simp] theorem pcg64_rotBits : pcg64.rotBits = 6 := by decide

private theorem hi_append (a b : BitVec 64) : ((a ++ b) >>> 64).setWidth 64 = a := by bv_decide

private theorem lo_append (a b : BitVec 64) : (a ++ b).setWidth 64 = b := by bv_decide

/-! ### PCG32 -/

/-- State of the PCG32 generator, `pcg_setseq_64_xsh_rr_32`. -/
structure PCG32 where
  /-- Current state. -/
  state : UInt64
  /-- Increment, odd. -/
  increment : UInt64
deriving Inhabited, BEq, Repr

namespace PCG32

/-- One linear congruential step. -/
@[inline, expose] def step (s : PCG32) : PCG32 :=
  { s with state := s.state * 6364136223846793005 + s.increment }

/-- The `XSH RR` output function. -/
@[inline, expose] def permute (state : UInt64) : UInt32 :=
  let x := ((state >>> 18 ^^^ state) >>> 27).toUInt32
  let rot := (state >>> 59).toUInt32
  x >>> rot ||| x <<< ((32 - rot) % 32)

/-- The output of the current state and the next state. -/
@[inline, expose] def next (s : PCG32) : UInt32 × PCG32 := (permute s.state, s.step)

/-- Update the state by a number of generation steps (default 1). -/
@[expose] def update (s : PCG32) : (steps : Nat := 1) → PCG32
  | 0 => s
  | steps+1 => s.step.update steps

/-- `srandom(initstate, initseq)`. -/
@[expose] def seed (initstate initseq : UInt64) : PCG32 :=
  let s := step ⟨0, initseq <<< 1 ||| 1⟩
  step { s with state := s.state + initstate }

instance : Std.Stream PCG32 UInt32 where
  next? s := s.next

instance : Engine PCG32 UInt32 where
  next := next
  toNat := UInt32.toNat
  min := 0
  max := 0xffffffff

/-- Convert to a generic `pcg32` state. -/
@[expose] def toState (s : PCG32) : State pcg32 := ⟨s.state.toBitVec, s.increment.toBitVec⟩

/-- Convert from a generic `pcg32` state. -/
@[expose] def ofState (s : State pcg32) : PCG32 := ⟨.ofBitVec s.state, .ofBitVec s.increment⟩

/-- `advance(delta)`: jump ahead by `delta` steps, in `O(log delta)` operations. -/
def advance (s : PCG32) (delta : Nat) : PCG32 := ofState (s.toState.advance delta)

@[simp] theorem toState_ofState (s : State pcg32) : (ofState s).toState = s := rfl

@[simp] theorem ofState_toState (s : PCG32) : ofState s.toState = s := rfl

theorem toState_step (s : PCG32) : s.step.toState = s.toState.step := by
  refine State.ext ?_ rfl
  show (s.state * 6364136223846793005 + s.increment).toBitVec =
    s.state.toBitVec * BitVec.ofNat 64 6364136223846793005 + s.increment.toBitVec
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_mul, UInt64.toBitVec_ofNat]

theorem toBitVec_permute (x : UInt64) : (permute x).toBitVec = pcg32.permute x.toBitVec := by
  simp only [permute, Config.permute, pcg32_rotBits]
  simp only [Config.rotr, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt32.toBitVec_mod,
    UInt32.toBitVec_sub, UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_xor]
  bv_decide

theorem toBitVec_next_fst (s : PCG32) : s.next.1.toBitVec = s.toState.next.1 := by
  simp only [next, State.next, toState, toBitVec_permute]; rfl

theorem toState_next_snd (s : PCG32) : s.next.2.toState = s.toState.next.2 := by
  simp only [next, State.next, toState_step]; rfl

theorem toState_update (s : PCG32) (n : Nat) : (s.update n).toState = s.toState.update n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [update, State.update, ih, toState_step]

/-- `toState` as a map of engines. -/
@[expose] def toStateHom : Engine.Hom PCG32 (State pcg32) where
  state := toState
  output := UInt32.toBitVec
  next_state s := Prod.ext (toBitVec_next_fst s).symm (toState_next_snd s).symm

end PCG32

/-! ### PCG64 -/

/-- State of the PCG64 generator, `pcg_setseq_128_xsl_rr_64`, or of `pcg_mcg_128_xsl_rr_64` with
increment `0`. -/
structure PCG64 where
  /-- Current state. -/
  state : U128
  /-- Increment, odd, or `0` for the multiplicative generator. -/
  increment : U128
deriving Inhabited, BEq, Repr

namespace PCG64

/-- The multiplier `0x2360ed051fc65da44385df649fccf645`. -/
@[inline, expose] def multiplier : U128 := ⟨0x2360ed051fc65da4, 0x4385df649fccf645⟩

/-- The linear congruential map `state ↦ multiplier * state + increment`. -/
@[inline, expose] def lcg (state increment : U128) : U128 := (state.mul multiplier).add increment

/-- One linear congruential step. -/
@[inline, expose] def step (s : PCG64) : PCG64 := ⟨lcg s.state s.increment, s.increment⟩

/-- The `XSL RR` output function. -/
@[inline, expose] def permute (state : U128) : UInt64 :=
  let x := state.hi ^^^ state.lo
  let rot := state.hi >>> 58
  x >>> rot ||| x <<< ((64 - rot) % 64)

/-- The next output and the next state: step, then the output of the new state. -/
@[inline, expose] def next (s : PCG64) : UInt64 × PCG64 :=
  let s := s.step
  (permute s.state, s)

/-- Update the state by a number of generation steps (default 1). -/
@[expose] def update (s : PCG64) : (steps : Nat := 1) → PCG64
  | 0 => s
  | steps+1 => s.step.update steps

/-- `srandom(initstate, initseq)`. -/
@[expose] def seed (initstate initseq : U128) : PCG64 :=
  let s := step ⟨⟨0, 0⟩, .ofNat (2 * initseq.toNat + 1)⟩
  step { s with state := s.state.add initstate }

/-- `srandom(initstate)` of the multiplicative generator: the state made odd, increment `0`. -/
@[expose] def seedMCG (initstate : U128) : PCG64 := ⟨⟨initstate.hi, initstate.lo ||| 1⟩, ⟨0, 0⟩⟩

instance : Std.Stream PCG64 UInt64 where
  next? s := s.next

instance : Engine PCG64 UInt64 where
  next := next
  toNat := UInt64.toNat
  min := 0
  max := 0xffffffffffffffff

/-- Convert to a generic `pcg64` state. -/
@[expose] def toState (s : PCG64) : State pcg64 := ⟨s.state.toBitVec, s.increment.toBitVec⟩

/-- Convert from a generic `pcg64` state. -/
@[expose] def ofState (s : State pcg64) : PCG64 := ⟨.ofNat s.state.toNat, .ofNat s.increment.toNat⟩

/-- `advance(delta)`: jump ahead by `delta` steps, in `O(log delta)` operations. -/
def advance (s : PCG64) (delta : Nat) : PCG64 := ofState (s.toState.advance delta)

private theorem toNat_multiplier : multiplier.toNat = mult128 := by
  simp only [multiplier, U128.toNat, mult128, UInt64.reduceToNat]

theorem toBitVec_lcg (state increment : U128) : (lcg state increment).toBitVec =
    state.toBitVec * BitVec.ofNat 128 mult128 + increment.toBitVec := by
  -- `simp` here makes the kernel recurse too deeply on `BitVec.ofNat 128 mult128`
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, U128.toNat_toBitVec,
    U128.toNat_toBitVec, U128.toNat_toBitVec, lcg, U128.toNat_add, U128.toNat_mul,
    toNat_multiplier, Nat.mod_eq_of_lt (a := mult128) (by decide)]

theorem toState_step (s : PCG64) : s.step.toState = s.toState.step := by
  cases s with | mk state increment =>
  exact State.ext (toBitVec_lcg state increment) rfl

theorem toBitVec_permute (x : U128) : (permute x).toBitVec = pcg64.permute x.toBitVec := by
  simp only [permute, Config.permute, pcg64_rotBits]
  simp only [Config.rotr, U128.toBitVec, UInt64.toBitVec_or, UInt64.toBitVec_xor,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt64.toBitVec_mod,
    UInt64.toBitVec_sub]
  bv_decide

theorem toBitVec_next_fst (s : PCG64) : s.next.1.toBitVec = s.toState.next.1 := by
  simp only [next, State.next, toBitVec_permute, ← toState_step]; rfl

theorem toState_next_snd (s : PCG64) : s.next.2.toState = s.toState.next.2 := by
  simp only [next, State.next, toState_step]; rfl

theorem toState_update (s : PCG64) (n : Nat) : (s.update n).toState = s.toState.update n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [update, State.update, ih, toState_step]

/-- `toState` as a map of engines. -/
@[expose] def toStateHom : Engine.Hom PCG64 (State pcg64) where
  state := toState
  output := UInt64.toBitVec
  next_state s := Prod.ext (toBitVec_next_fst s).symm (toState_next_snd s).symm

end PCG64

/-! ### PCG64 DXSM -/

/-- State of the PCG64 DXSM generator, `pcg_cm_setseq_128_dxsm_64`. -/
structure PCG64DXSM where
  /-- Current state. -/
  state : U128
  /-- Increment, odd. -/
  increment : U128
deriving Inhabited, BEq, Repr

namespace PCG64DXSM

/-- The "cheap multiplier" `0xda942042e4dd58b5`. -/
@[inline, expose] def multiplier : UInt64 := 0xda942042e4dd58b5

/-- The linear congruential map `state ↦ multiplier * state + increment`. -/
@[inline, expose] def lcg (state increment : U128) : U128 := (state.mul64 multiplier).add increment

/-- One linear congruential step. -/
@[inline, expose] def step (s : PCG64DXSM) : PCG64DXSM := ⟨lcg s.state s.increment, s.increment⟩

/-- The `DXSM` output function. -/
@[inline, expose] def permute (state : U128) : UInt64 :=
  let hi := state.hi
  let lo := state.lo ||| 1
  let hi := hi ^^^ hi >>> 32
  let hi := hi * multiplier
  let hi := hi ^^^ hi >>> 48
  hi * lo

/-- The output of the current state and the next state. -/
@[inline, expose] def next (s : PCG64DXSM) : UInt64 × PCG64DXSM := (permute s.state, s.step)

/-- Update the state by a number of generation steps (default 1). -/
@[expose] def update (s : PCG64DXSM) : (steps : Nat := 1) → PCG64DXSM
  | 0 => s
  | steps+1 => s.step.update steps

/-- `srandom(initstate, initseq)`. -/
@[expose] def seed (initstate initseq : U128) : PCG64DXSM :=
  let s := step ⟨⟨0, 0⟩, .ofNat (2 * initseq.toNat + 1)⟩
  step { s with state := s.state.add initstate }

instance : Std.Stream PCG64DXSM UInt64 where
  next? s := s.next

instance : Engine PCG64DXSM UInt64 where
  next := next
  toNat := UInt64.toNat
  min := 0
  max := 0xffffffffffffffff

/-- Convert to a generic `pcg64_dxsm` state. -/
@[expose] def toState (s : PCG64DXSM) : State pcg64_dxsm := ⟨s.state.toBitVec, s.increment.toBitVec⟩

/-- Convert from a generic `pcg64_dxsm` state. -/
@[expose] def ofState (s : State pcg64_dxsm) : PCG64DXSM :=
  ⟨.ofNat s.state.toNat, .ofNat s.increment.toNat⟩

/-- `advance(delta)`: jump ahead by `delta` steps, in `O(log delta)` operations. -/
def advance (s : PCG64DXSM) (delta : Nat) : PCG64DXSM := ofState (s.toState.advance delta)

theorem toBitVec_lcg (state increment : U128) : (lcg state increment).toBitVec =
    state.toBitVec * BitVec.ofNat 128 multCheap + increment.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, U128.toNat_toBitVec,
    U128.toNat_toBitVec, U128.toNat_toBitVec, lcg, U128.toNat_add, U128.toNat_mul64,
    Nat.mod_eq_of_lt (a := multCheap) (by decide)]
  rfl

theorem toState_step (s : PCG64DXSM) : s.step.toState = s.toState.step := by
  cases s with | mk state increment =>
  exact State.ext (toBitVec_lcg state increment) rfl

private theorem toBitVec_multiplier : multiplier.toBitVec = BitVec.ofNat 64 multCheap := rfl

theorem toBitVec_permute (x : U128) : (permute x).toBitVec = pcg64_dxsm.permute x.toBitVec := by
  cases x with | mk hi lo =>
  simp only [permute, Config.permute, U128.toBitVec, hi_append, lo_append, UInt64.toBitVec_or,
    UInt64.toBitVec_xor, UInt64.toBitVec_mul, UInt64.toBitVec_shiftRight, toBitVec_multiplier]
  bv_decide

theorem toBitVec_next_fst (s : PCG64DXSM) : s.next.1.toBitVec = s.toState.next.1 := by
  simp only [next, State.next, toBitVec_permute]; rfl

theorem toState_next_snd (s : PCG64DXSM) : s.next.2.toState = s.toState.next.2 := by
  simp only [next, State.next, toState_step]; rfl

theorem toState_update (s : PCG64DXSM) (n : Nat) :
    (s.update n).toState = s.toState.update n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [update, State.update, ih, toState_step]

/-- `toState` as a map of engines. -/
@[expose] def toStateHom : Engine.Hom PCG64DXSM (State pcg64_dxsm) where
  state := toState
  output := UInt64.toBitVec
  next_state s := Prod.ext (toBitVec_next_fst s).symm (toState_next_snd s).symm

end PCG64DXSM


end Random.PCG
