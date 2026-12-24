/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Philox
import all Random.Philox

public section

/-! # Philox4x32-10 and Philox4x64-10 on fixed-width words

Implementations of the Philox4x32-10 and Philox4x64-10 generators using `UInt32` and `UInt64`
words. They produce the same outputs as the generic implementation in `Random.Philox` with the
configurations `philox4x32` and `philox4x64`, but are much faster since they avoid `BitVec`
arithmetic. Both `Std.Stream` interfaces are provided, as well as conversions to and from the
generic states.

The agreement with the generic implementation is proved: the bijections `Philox4x32.philox` and
`Philox4x64.philox` agree with `Config.philox`, and `toState` commutes with `ofKey`, `init`,
`next` and `update`.

Sample usage:
```
import Random.Philox.Philox4

open Random.Philox

#eval Philox4x32.init.next.1 -- 3587538684
#eval Philox4x32.philox #v[0, 0] #v[0, 0, 0, 0]
  -- #v[1713891541, 3781805453, 3159862348, 2600524760]
```
-/

namespace Random.Philox

/-- Pass the high and low words of the product of `a` and `b` to `f`. -/
@[inline] private def mulHiLo32 (a b : UInt32) (f : UInt32 → UInt32 → α) : α :=
  let p := a.toUInt64 * b.toUInt64
  f (p >>> 32).toUInt32 p.toUInt32

private theorem mulHiLo32_eq (a b : UInt32) (f : UInt32 → UInt32 → α) :
    mulHiLo32 a b f = f (.ofBitVec (mulHi a.toBitVec b.toBitVec)) (a * b) := by
  have : a.toNat * b.toNat < 2 ^ 64 :=
    calc a.toNat * b.toNat < 2^32 * 2^32 := Nat.mul_lt_mul'' a.toNat_lt b.toNat_lt
      _ = 2^64 := by decide
  simp only [mulHiLo32]
  congr 1
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp [mulHi, Nat.mod_eq_of_lt this, Nat.shiftRight_eq_div_pow]
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp

private theorem mulHi64_aux (a b : Nat) :
    a / 2^32 * (b / 2^32) + a % 2^32 * (b / 2^32) / 2^32 + a / 2^32 * (b % 2^32) / 2^32 +
      (a % 2^32 * (b % 2^32) / 2^32 + a % 2^32 * (b / 2^32) % 2^32 +
        a / 2^32 * (b % 2^32) % 2^32) / 2^32 = a * b / 2^64 := by
  have hab : a * b = a / 2^32 * (b / 2^32) * 2^64 +
      (a % 2^32 * (b / 2^32) + a / 2^32 * (b % 2^32)) * 2^32 + a % 2^32 * (b % 2^32) := by
    conv => lhs; rw [← Nat.div_add_mod a (2^32), ← Nat.div_add_mod b (2^32)]
    grind
  generalize a / 2^32 * (b / 2^32) = p11 at *
  generalize a % 2^32 * (b / 2^32) = p01 at *
  generalize a / 2^32 * (b % 2^32) = p10 at *
  generalize a % 2^32 * (b % 2^32) = p00 at *
  generalize a * b = ab at *
  omega

/-- Pass the high and low words of the product of `a` and `b` to `f`. -/
@[inline] private def mulHiLo64 (a b : UInt64) (f : UInt64 → UInt64 → α) : α :=
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let p01 := a0 * b1
  let p10 := a1 * b0
  let mid := ((a0 * b0) >>> 32) + (p01 &&& 0xFFFFFFFF) + (p10 &&& 0xFFFFFFFF)
  f (a1 * b1 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)) (a * b)

private theorem toNat_mulHi64 (a b : UInt64) :
    ((a >>> 32) * (b >>> 32) + (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) >>> 32) +
      (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
      (((((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
        (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) &&& (0xFFFFFFFF : UInt64)) +
        (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64))) >>> 32)).toNat =
      a.toNat * b.toNat / 2^64 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have m (x y : Nat) (hx : x < 2^32) (hy : y < 2^32) : x * y < 2^64 :=
    calc x * y < 2^32 * 2^32 := Nat.mul_lt_mul'' hx hy
      _ = 2^64 := by decide
  have e1 : (0xFFFFFFFF : UInt64).toNat = 2^32 - 1 := rfl
  have hA0 : (a &&& 0xFFFFFFFF).toNat = a.toNat % 2^32 := by
    rw [UInt64.toNat_and, e1, Nat.and_two_pow_sub_one_eq_mod]
  have hB0 : (b &&& 0xFFFFFFFF).toNat = b.toNat % 2^32 := by
    rw [UInt64.toNat_and, e1, Nat.and_two_pow_sub_one_eq_mod]
  have hA1 : (a >>> 32).toNat = a.toNat / 2^32 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hB1 : (b >>> 32).toNat = b.toNat / 2^32 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have key := mulHi64_aux a.toNat b.toNat
  have : a.toNat * b.toNat / 2^64 < 2^64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' ha hb) (by decide)
  have b1 := m (a.toNat / 2^32) (b.toNat / 2^32) (by omega) (by omega)
  have b2 := m (a.toNat % 2^32) (b.toNat / 2^32) (by omega) (by omega)
  have b3 := m (a.toNat / 2^32) (b.toNat % 2^32) (by omega) (by omega)
  have b4 := m (a.toNat % 2^32) (b.toNat % 2^32) (by omega) (by omega)
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_shiftRight, hA0, hB0, hA1, hB1,
    UInt64.toNat_and, e1, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    UInt64.toNat_ofNat, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2, Nat.mod_eq_of_lt b3,
    Nat.mod_eq_of_lt b4]
  simp only [Nat.reduceMod, Nat.reducePow] at *
  generalize a.toNat / 4294967296 * (b.toNat / 4294967296) = p11 at *
  generalize a.toNat % 4294967296 * (b.toNat / 4294967296) = p01 at *
  generalize a.toNat / 4294967296 * (b.toNat % 4294967296) = p10 at *
  generalize a.toNat % 4294967296 * (b.toNat % 4294967296) = p00 at *
  generalize a.toNat * b.toNat = ab at *
  omega

private theorem mulHiLo64_eq (a b : UInt64) (f : UInt64 → UInt64 → α) :
    mulHiLo64 a b f = f (.ofBitVec (mulHi a.toBitVec b.toBitVec)) (a * b) := by
  simp only [mulHiLo64]
  congr 1
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, toNat_mulHi64]
  have : a.toNat * b.toNat / 2^64 < 2^64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' a.toNat_lt b.toNat_lt) (by decide)
  simp [mulHi, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt this]

/-! ## Philox4x32-10 -/

/-- State of the Philox4x32-10 generator on `UInt32` words. -/
structure Philox4x32 where
  /-- First key word. -/
  k0 : UInt32
  /-- Second key word. -/
  k1 : UInt32
  /-- Counter word 0 (least significant). -/
  x0 : UInt32
  /-- Counter word 1. -/
  x1 : UInt32
  /-- Counter word 2. -/
  x2 : UInt32
  /-- Counter word 3 (most significant). -/
  x3 : UInt32
  /-- Output word 0. -/
  y0 : UInt32
  /-- Output word 1. -/
  y1 : UInt32
  /-- Output word 2. -/
  y2 : UInt32
  /-- Output word 3. -/
  y3 : UInt32
  /-- Index of the last output used. -/
  index : Fin 4

namespace Philox4x32

/-- Set the output words to the image of the counter under the Philox4x32-10 bijection. -/
def generate (s : Philox4x32) : Philox4x32 :=
  loop 10 s.k0 s.k1 s.x0 s.x1 s.x2 s.x3
where
  /-- Apply a number of rounds, starting with the round key `(k0, k1)`. -/
  loop : Nat → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Philox4x32
    | 0, _, _, y0, y1, y2, y3 => { s with y0, y1, y2, y3 }
    | r+1, k0, k1, x0, x1, x2, x3 =>
      mulHiLo32 x2 0xCD9E8D57 fun hi1 lo1 => mulHiLo32 x0 0xD2511F53 fun hi0 lo0 =>
      loop r (k0 + 0x9E3779B9) (k1 + 0xBB67AE85) (hi1 ^^^ k0 ^^^ x1) lo1 (hi0 ^^^ k1 ^^^ x3) lo0

/-- Philox4x32-10 engine with the given key and starting counter (default `0`). -/
def ofKey (key : Vector UInt32 2) (ctr : Vector UInt32 4 := #v[0, 0, 0, 0]) : Philox4x32 :=
  ⟨key[0], key[1], ctr[0], ctr[1], ctr[2], ctr[3], 0, 0, 0, 0, 3⟩

/-- The Philox4x32-10 bijection: the block of outputs for the given key and counter. -/
def philox (key : Vector UInt32 2) (ctr : Vector UInt32 4) : Vector UInt32 4 :=
  let s := (ofKey key ctr).generate
  #v[s.y0, s.y1, s.y2, s.y3]

/-- Philox4x32-10 initialization given an optional seed (default `20111115`, as for C++
`std::philox4x32`). -/
def init (seed : UInt32 := 20111115) : Philox4x32 := ofKey #v[seed, 0]

/-- Increment the counter. -/
@[inline] def incr (s : Philox4x32) : Philox4x32 :=
  let x0 := s.x0 + 1
  if x0 ≠ 0 then { s with x0 } else
  let x1 := s.x1 + 1
  if x1 ≠ 0 then { s with x0, x1 } else
  let x2 := s.x2 + 1
  if x2 ≠ 0 then { s with x0, x1, x2 } else
  { s with x0, x1, x2, x3 := s.x3 + 1 }

/-- Output word at the given index. -/
@[inline] def get (s : Philox4x32) : Fin 4 → UInt32
  | ⟨0, _⟩ => s.y0
  | ⟨1, _⟩ => s.y1
  | ⟨2, _⟩ => s.y2
  | ⟨3, _⟩ => s.y3

/-- Philox4x32-10 iteration. -/
@[inline] def next (s : Philox4x32) : UInt32 × Philox4x32 :=
  if h : s.index.val + 1 < 4 then
    let i : Fin 4 := ⟨s.index.val + 1, h⟩
    (s.get i, { s with index := i })
  else
    let s := s.generate
    (s.y0, { s.incr with index := 0 })

/-- Update the state by a number of generation steps (default 1). -/
def update (s : Philox4x32) : (steps : Nat := 1) → Philox4x32
  | 0 => s
  | steps+1 => s.next.2.update steps

instance : Std.Stream Philox4x32 UInt32 where
  next? s := s.next

/-- Convert to the generic state. -/
def toState (s : Philox4x32) : State philox4x32 :=
  ⟨#v[s.k0.toBitVec, s.k1.toBitVec],
    #v[s.x0.toBitVec, s.x1.toBitVec, s.x2.toBitVec, s.x3.toBitVec],
    #v[s.y0.toBitVec, s.y1.toBitVec, s.y2.toBitVec, s.y3.toBitVec], s.index⟩

/-- Convert from the generic state. -/
def ofState (s : State philox4x32) : Philox4x32 :=
  ⟨.ofBitVec s.key[0], .ofBitVec s.key[1], .ofBitVec s.counter[0], .ofBitVec s.counter[1],
    .ofBitVec s.counter[2], .ofBitVec s.counter[3], .ofBitVec s.output[0], .ofBitVec s.output[1],
    .ofBitVec s.output[2], .ofBitVec s.output[3], s.index⟩

private theorem round_eq (k0 k1 x0 x1 x2 x3 : UInt32) :
    Config.round (cfg := philox4x32) #v[k0.toBitVec, k1.toBitVec]
      #v[x0.toBitVec, x1.toBitVec, x2.toBitVec, x3.toBitVec] =
    #v[mulHi x2.toBitVec 0xCD9E8D57 ^^^ k0.toBitVec ^^^ x1.toBitVec, (x2 * 0xCD9E8D57).toBitVec,
      mulHi x0.toBitVec 0xD2511F53 ^^^ k1.toBitVec ^^^ x3.toBitVec,
      (x0 * 0xD2511F53).toBitVec] := by
  apply Vector.ext; intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [Config.round]

private theorem key_bump (k0 k1 : UInt32) :
    Vector.zipWith (· + ·) #v[k0.toBitVec, k1.toBitVec] philox4x32.roundConsts =
      #v[(k0 + 0x9E3779B9).toBitVec, (k1 + 0xBB67AE85).toBitVec] := by
  apply Vector.ext; intro i hi
  match i, hi with
  | 0, _ | 1, _ => simp

private theorem generate_loop_eq (s : Philox4x32) (r : Nat) (k0 k1 x0 x1 x2 x3 : UInt32) :
    (generate.loop s r k0 k1 x0 x1 x2 x3).toState =
      { s.toState with output := (Config.philox.loop (cfg := philox4x32) r
          #v[k0.toBitVec, k1.toBitVec]
          #v[x0.toBitVec, x1.toBitVec, x2.toBitVec, x3.toBitVec]) } := by
  induction r generalizing k0 k1 x0 x1 x2 x3 with
  | zero => rfl
  | succ r ih =>
    rw [generate.loop, mulHiLo32_eq, mulHiLo32_eq, ih, Config.philox.loop, round_eq,
      key_bump]
    simp

theorem toState_generate (s : Philox4x32) :
    s.generate.toState =
      { s.toState with output := philox4x32.philox s.toState.key s.toState.counter } :=
  generate_loop_eq ..

theorem map_philox (key : Vector UInt32 2) (ctr : Vector UInt32 4) :
    (philox key ctr).map UInt32.toBitVec =
      philox4x32.philox (key.map UInt32.toBitVec) (ctr.map UInt32.toBitVec) := by
  have hk : key.map UInt32.toBitVec = #v[key[0].toBitVec, key[1].toBitVec] := by
    apply Vector.ext; intro i hi
    match i, hi with
    | 0, _ | 1, _ => simp
  have hc : ctr.map UInt32.toBitVec =
      #v[ctr[0].toBitVec, ctr[1].toBitVec, ctr[2].toBitVec, ctr[3].toBitVec] := by
    apply Vector.ext; intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp
  have := congrArg State.output (toState_generate (ofKey key ctr))
  rw [hk, hc]
  simp only [toState] at this
  simp only [philox]
  refine Eq.trans ?_ this
  simp

private theorem vector2_eta (v : Vector α 2) : #v[v[0], v[1]] = v := by
  apply Vector.ext; intro i hi
  match i, hi with
  | 0, _ | 1, _ => rfl

private theorem vector4_eta (v : Vector α 4) : #v[v[0], v[1], v[2], v[3]] = v := by
  apply Vector.ext; intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem toBitVec_add_one (x : UInt32) : x.toBitVec + 1#32 = (x + 1).toBitVec := rfl

private theorem toBitVec_eq_zero (x : UInt32) : x.toBitVec = 0#32 ↔ x = 0 := by
  rw [← UInt32.toBitVec_inj]; rfl

theorem toState_incr (s : Philox4x32) :
    s.incr.toState = { s.toState with counter := Config.incr s.toState.counter } := by
  simp only [incr, Config.incr]
  by_cases h0 : s.x0 + 1 = 0 <;> by_cases h1 : s.x1 + 1 = 0 <;> by_cases h2 : s.x2 + 1 = 0 <;>
    simp [h0, h1, h2, toState, Config.incr.loop, toBitVec_add_one, toBitVec_eq_zero,
      -UInt32.toBitVec_add]

theorem toState_next (s : Philox4x32) :
    (s.next.1.toBitVec, s.next.2.toState) = s.toState.next := by
  simp only [next, State.next]
  by_cases h : s.index.val + 1 < 4
  · simp only [h, ↓reduceDIte]
    rcases s with ⟨k0, k1, x0, x1, x2, x3, y0, y1, y2, y3, ⟨i, hi⟩⟩
    match i, hi, h with
    | 0, _, _ | 1, _, _ | 2, _, _ => rfl
  · simp only [h, ↓reduceDIte]
    have h' : ¬ (s.toState.index.val + 1 < 4) := h
    have e0 : s.generate.y0.toBitVec = s.generate.toState.output[0] := rfl
    have e1 (t : Philox4x32) : ({ t with index := 0 } : Philox4x32).toState =
      { t.toState with index := 0 } := rfl
    simp only [h', ↓reduceDIte]
    rw [e0, e1, toState_incr, toState_generate]
    rfl

theorem toBitVec_next_fst (s : Philox4x32) : s.next.1.toBitVec = s.toState.next.1 :=
  congrArg Prod.fst (toState_next s)

theorem toState_next_snd (s : Philox4x32) : s.next.2.toState = s.toState.next.2 :=
  congrArg Prod.snd (toState_next s)

theorem toState_update (s : Philox4x32) (n : Nat) : (s.update n).toState = s.toState.update n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [update, State.update, ih, toState_next_snd]

theorem toState_ofKey (key : Vector UInt32 2) (ctr : Vector UInt32 4) :
    (ofKey key ctr).toState =
      philox4x32.ofKey (key.map UInt32.toBitVec) (ctr.map UInt32.toBitVec) := by
  simp only [toState, ofKey, Config.ofKey]
  rw [← vector2_eta (key.map _), ← vector4_eta (ctr.map _)]
  simp only [Vector.getElem_map]
  congr 1
  apply Vector.ext; intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp

theorem toState_init (seed : UInt32) : (init seed).toState = philox4x32.init seed.toBitVec := by
  simp only [init, toState_ofKey, Config.init]
  congr <;> apply Vector.ext <;> intro i hi
  · match i, hi with
    | 0, _ | 1, _ => simp
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp

@[simp] theorem toState_ofState (s : State philox4x32) : (ofState s).toState = s := by
  rcases s with ⟨key, counter, output, index⟩
  simp only [toState, ofState, UInt32.toBitVec_ofBitVec]
  congr 1
  · exact vector2_eta (α := BitVec 32) key
  · exact vector4_eta (α := BitVec 32) counter
  · exact vector4_eta (α := BitVec 32) output

@[simp] theorem ofState_toState (s : Philox4x32) : ofState s.toState = s := by
  simp [toState, ofState]

end Philox4x32

/-! ## Philox4x64-10 -/

/-- State of the Philox4x64-10 generator on `UInt64` words. -/
structure Philox4x64 where
  /-- First key word. -/
  k0 : UInt64
  /-- Second key word. -/
  k1 : UInt64
  /-- Counter word 0 (least significant). -/
  x0 : UInt64
  /-- Counter word 1. -/
  x1 : UInt64
  /-- Counter word 2. -/
  x2 : UInt64
  /-- Counter word 3 (most significant). -/
  x3 : UInt64
  /-- Output word 0. -/
  y0 : UInt64
  /-- Output word 1. -/
  y1 : UInt64
  /-- Output word 2. -/
  y2 : UInt64
  /-- Output word 3. -/
  y3 : UInt64
  /-- Index of the last output used. -/
  index : Fin 4

namespace Philox4x64

/-- Set the output words to the image of the counter under the Philox4x64-10 bijection. -/
def generate (s : Philox4x64) : Philox4x64 :=
  loop 10 s.k0 s.k1 s.x0 s.x1 s.x2 s.x3
where
  /-- Apply a number of rounds, starting with the round key `(k0, k1)`. -/
  loop : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Philox4x64
    | 0, _, _, y0, y1, y2, y3 => { s with y0, y1, y2, y3 }
    | r+1, k0, k1, x0, x1, x2, x3 =>
      mulHiLo64 x2 0xCA5A826395121157 fun hi1 lo1 => mulHiLo64 x0 0xD2E7470EE14C6C93 fun hi0 lo0 =>
      loop r (k0 + 0x9E3779B97F4A7C15) (k1 + 0xBB67AE8584CAA73B) (hi1 ^^^ k0 ^^^ x1) lo1
        (hi0 ^^^ k1 ^^^ x3) lo0

/-- Philox4x64-10 engine with the given key and starting counter (default `0`). -/
def ofKey (key : Vector UInt64 2) (ctr : Vector UInt64 4 := #v[0, 0, 0, 0]) : Philox4x64 :=
  ⟨key[0], key[1], ctr[0], ctr[1], ctr[2], ctr[3], 0, 0, 0, 0, 3⟩

/-- The Philox4x64-10 bijection: the block of outputs for the given key and counter. -/
def philox (key : Vector UInt64 2) (ctr : Vector UInt64 4) : Vector UInt64 4 :=
  let s := (ofKey key ctr).generate
  #v[s.y0, s.y1, s.y2, s.y3]

/-- Philox4x64-10 initialization given an optional seed (default `20111115`, as for C++
`std::philox4x64`). -/
def init (seed : UInt64 := 20111115) : Philox4x64 := ofKey #v[seed, 0]

/-- Increment the counter. -/
@[inline] def incr (s : Philox4x64) : Philox4x64 :=
  let x0 := s.x0 + 1
  if x0 ≠ 0 then { s with x0 } else
  let x1 := s.x1 + 1
  if x1 ≠ 0 then { s with x0, x1 } else
  let x2 := s.x2 + 1
  if x2 ≠ 0 then { s with x0, x1, x2 } else
  { s with x0, x1, x2, x3 := s.x3 + 1 }

/-- Output word at the given index. -/
@[inline] def get (s : Philox4x64) : Fin 4 → UInt64
  | ⟨0, _⟩ => s.y0
  | ⟨1, _⟩ => s.y1
  | ⟨2, _⟩ => s.y2
  | ⟨3, _⟩ => s.y3

/-- Philox4x64-10 iteration. -/
@[inline] def next (s : Philox4x64) : UInt64 × Philox4x64 :=
  if h : s.index.val + 1 < 4 then
    let i : Fin 4 := ⟨s.index.val + 1, h⟩
    (s.get i, { s with index := i })
  else
    let s := s.generate
    (s.y0, { s.incr with index := 0 })

/-- Update the state by a number of generation steps (default 1). -/
def update (s : Philox4x64) : (steps : Nat := 1) → Philox4x64
  | 0 => s
  | steps+1 => s.next.2.update steps

instance : Std.Stream Philox4x64 UInt64 where
  next? s := s.next

/-- Convert to the generic state. -/
def toState (s : Philox4x64) : State philox4x64 :=
  ⟨#v[s.k0.toBitVec, s.k1.toBitVec],
    #v[s.x0.toBitVec, s.x1.toBitVec, s.x2.toBitVec, s.x3.toBitVec],
    #v[s.y0.toBitVec, s.y1.toBitVec, s.y2.toBitVec, s.y3.toBitVec], s.index⟩

/-- Convert from the generic state. -/
def ofState (s : State philox4x64) : Philox4x64 :=
  ⟨.ofBitVec s.key[0], .ofBitVec s.key[1], .ofBitVec s.counter[0], .ofBitVec s.counter[1],
    .ofBitVec s.counter[2], .ofBitVec s.counter[3], .ofBitVec s.output[0], .ofBitVec s.output[1],
    .ofBitVec s.output[2], .ofBitVec s.output[3], s.index⟩

private theorem round_eq (k0 k1 x0 x1 x2 x3 : UInt64) :
    Config.round (cfg := philox4x64) #v[k0.toBitVec, k1.toBitVec]
      #v[x0.toBitVec, x1.toBitVec, x2.toBitVec, x3.toBitVec] =
    #v[mulHi x2.toBitVec 0xCA5A826395121157 ^^^ k0.toBitVec ^^^ x1.toBitVec,
      (x2 * 0xCA5A826395121157).toBitVec,
      mulHi x0.toBitVec 0xD2E7470EE14C6C93 ^^^ k1.toBitVec ^^^ x3.toBitVec,
      (x0 * 0xD2E7470EE14C6C93).toBitVec] := by
  apply Vector.ext; intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [Config.round]

private theorem key_bump (k0 k1 : UInt64) :
    Vector.zipWith (· + ·) #v[k0.toBitVec, k1.toBitVec] philox4x64.roundConsts =
      #v[(k0 + 0x9E3779B97F4A7C15).toBitVec, (k1 + 0xBB67AE8584CAA73B).toBitVec] := by
  apply Vector.ext; intro i hi
  match i, hi with
  | 0, _ | 1, _ => simp

private theorem generate_loop_eq (s : Philox4x64) (r : Nat) (k0 k1 x0 x1 x2 x3 : UInt64) :
    (generate.loop s r k0 k1 x0 x1 x2 x3).toState =
      { s.toState with output := (Config.philox.loop (cfg := philox4x64) r
          #v[k0.toBitVec, k1.toBitVec]
          #v[x0.toBitVec, x1.toBitVec, x2.toBitVec, x3.toBitVec]) } := by
  induction r generalizing k0 k1 x0 x1 x2 x3 with
  | zero => rfl
  | succ r ih =>
    rw [generate.loop, mulHiLo64_eq, mulHiLo64_eq, ih, Config.philox.loop, round_eq,
      key_bump]
    simp

theorem toState_generate (s : Philox4x64) :
    s.generate.toState =
      { s.toState with output := philox4x64.philox s.toState.key s.toState.counter } :=
  generate_loop_eq ..

theorem map_philox (key : Vector UInt64 2) (ctr : Vector UInt64 4) :
    (philox key ctr).map UInt64.toBitVec =
      philox4x64.philox (key.map UInt64.toBitVec) (ctr.map UInt64.toBitVec) := by
  have hk : key.map UInt64.toBitVec = #v[key[0].toBitVec, key[1].toBitVec] := by
    apply Vector.ext; intro i hi
    match i, hi with
    | 0, _ | 1, _ => simp
  have hc : ctr.map UInt64.toBitVec =
      #v[ctr[0].toBitVec, ctr[1].toBitVec, ctr[2].toBitVec, ctr[3].toBitVec] := by
    apply Vector.ext; intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp
  have := congrArg State.output (toState_generate (ofKey key ctr))
  rw [hk, hc]
  simp only [toState] at this
  simp only [philox]
  refine Eq.trans ?_ this
  simp

private theorem vector2_eta (v : Vector α 2) : #v[v[0], v[1]] = v := by
  apply Vector.ext; intro i hi
  match i, hi with
  | 0, _ | 1, _ => rfl

private theorem vector4_eta (v : Vector α 4) : #v[v[0], v[1], v[2], v[3]] = v := by
  apply Vector.ext; intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem toBitVec_add_one (x : UInt64) : x.toBitVec + 1#64 = (x + 1).toBitVec := rfl

private theorem toBitVec_eq_zero (x : UInt64) : x.toBitVec = 0#64 ↔ x = 0 := by
  rw [← UInt64.toBitVec_inj]; rfl

theorem toState_incr (s : Philox4x64) :
    s.incr.toState = { s.toState with counter := Config.incr s.toState.counter } := by
  simp only [incr, Config.incr]
  by_cases h0 : s.x0 + 1 = 0 <;> by_cases h1 : s.x1 + 1 = 0 <;> by_cases h2 : s.x2 + 1 = 0 <;>
    simp [h0, h1, h2, toState, Config.incr.loop, toBitVec_add_one, toBitVec_eq_zero,
      -UInt64.toBitVec_add]

theorem toState_next (s : Philox4x64) :
    (s.next.1.toBitVec, s.next.2.toState) = s.toState.next := by
  simp only [next, State.next]
  by_cases h : s.index.val + 1 < 4
  · simp only [h, ↓reduceDIte]
    rcases s with ⟨k0, k1, x0, x1, x2, x3, y0, y1, y2, y3, ⟨i, hi⟩⟩
    match i, hi, h with
    | 0, _, _ | 1, _, _ | 2, _, _ => rfl
  · simp only [h, ↓reduceDIte]
    have h' : ¬ (s.toState.index.val + 1 < 4) := h
    have e0 : s.generate.y0.toBitVec = s.generate.toState.output[0] := rfl
    have e1 (t : Philox4x64) : ({ t with index := 0 } : Philox4x64).toState =
      { t.toState with index := 0 } := rfl
    simp only [h', ↓reduceDIte]
    rw [e0, e1, toState_incr, toState_generate]
    rfl

theorem toBitVec_next_fst (s : Philox4x64) : s.next.1.toBitVec = s.toState.next.1 :=
  congrArg Prod.fst (toState_next s)

theorem toState_next_snd (s : Philox4x64) : s.next.2.toState = s.toState.next.2 :=
  congrArg Prod.snd (toState_next s)

theorem toState_update (s : Philox4x64) (n : Nat) : (s.update n).toState = s.toState.update n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [update, State.update, ih, toState_next_snd]

theorem toState_ofKey (key : Vector UInt64 2) (ctr : Vector UInt64 4) :
    (ofKey key ctr).toState =
      philox4x64.ofKey (key.map UInt64.toBitVec) (ctr.map UInt64.toBitVec) := by
  simp only [toState, ofKey, Config.ofKey]
  rw [← vector2_eta (key.map _), ← vector4_eta (ctr.map _)]
  simp only [Vector.getElem_map]
  congr 1
  apply Vector.ext; intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp

theorem toState_init (seed : UInt64) : (init seed).toState = philox4x64.init seed.toBitVec := by
  simp only [init, toState_ofKey, Config.init]
  congr <;> apply Vector.ext <;> intro i hi
  · match i, hi with
    | 0, _ | 1, _ => simp
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp

@[simp] theorem toState_ofState (s : State philox4x64) : (ofState s).toState = s := by
  rcases s with ⟨key, counter, output, index⟩
  simp only [toState, ofState, UInt64.toBitVec_ofBitVec]
  congr 1
  · exact vector2_eta (α := BitVec 64) key
  · exact vector4_eta (α := BitVec 64) counter
  · exact vector4_eta (α := BitVec 64) output

@[simp] theorem ofState_toState (s : Philox4x64) : ofState s.toState = s := by
  simp [toState, ofState]

end Philox4x64
