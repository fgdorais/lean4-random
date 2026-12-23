/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.MersenneTwister

public section

/-! # Standard Mersenne Twisters on fixed-width words

Implementations of the standard 32-bit MT19937 and 64-bit MT19937-64 Mersenne Twisters using
`UInt32` and `UInt64` words. They produce the same outputs as the generic implementation in
`Random.MersenneTwister` with the configurations `mt19937` and `mt19937_64`, but are much faster
since they avoid `BitVec` arithmetic. Both `Std.Stream` interfaces are provided, as well as
conversions to and from the generic states.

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

end MT19937_64
