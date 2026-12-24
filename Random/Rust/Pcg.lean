/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Rust.Rng

public section

/-! # Rust's PCG generators

The generators of O'Neill's PCG family in Rust's `rand_pcg` crate: `Pcg32` (`Lcg64Xsh32`), `Pcg64`
(`Lcg128Xsl64`), `Pcg64Mcg` (`Mcg128Xsl64`) and `Pcg64Dxsm` (`Lcg128CmDxsm64`). From the same seed,
`nextU32`, `nextU64` and `fillBytes` give the same values as Rust, and `advance` jumps ahead.

`new state stream` is Rust's `new(state, stream)`, `fromSeed` is `from_seed`, and `seedFromU64` is
`seed_from_u64`, which seeds them with the PCG32 outputs of `Rng.seedFromU64`. The 128-bit states
are natural numbers below `2 ^ 128`.

This follows `rand_pcg` 0.10.

Sample usage:
```
import Random.Rust.Pcg

open Random.Rust

#eval (Pcg32.new 42 54).nextU32.1 -- 2707161783
```
-/

namespace Random.Rust

/-- `advance`: the affine map `x ↦ m * x + c` iterated `delta` times, applied to `x` modulo `2 ^ w`,
in `O(log delta)` steps. -/
def lcgAdvance (w m c x delta : Nat) : Nat :=
  loop 1 0 m c delta
where
  /-- The accumulated map `x ↦ am * x + ac`, the current one `x ↦ cm * x + cc`. -/
  loop (am ac cm cc : Nat) (d : Nat) : Nat :=
    if d = 0 then (am * x + ac) % 2 ^ w else
    let (am, ac) := if d % 2 = 1 then (am * cm % 2 ^ w, (ac * cm + cc) % 2 ^ w) else (am, ac)
    loop am ac (cm * cm % 2 ^ w) ((cm + 1) * cc % 2 ^ w) (d / 2)
  termination_by d
  decreasing_by lia

/-- `Pcg32`: a 64-bit LCG with the XSH RR output function. -/
structure Pcg32 where
  /-- The state. -/
  state : UInt64
  /-- The increment, odd. -/
  increment : UInt64
  deriving Inhabited, BEq, Repr

namespace Pcg32

/-- The multiplier `6364136223846793005`. -/
@[inline] def multiplier : UInt64 := 6364136223846793005

/-- `from_state_incr`: add the increment to the state, then step. -/
def fromStateIncr (state increment : UInt64) : Pcg32 :=
  ⟨(state + increment) * multiplier + increment, increment⟩

/-- `new(state, stream)`. -/
def new (state stream : UInt64) : Pcg32 := fromStateIncr state (stream <<< 1 ||| 1)

/-- `from_seed(seed)`: the state and increment from the two little endian words of `seed`. -/
def fromSeed (seed : ByteArray) : Pcg32 :=
  fromStateIncr (Rng.readU64 seed 0) (Rng.readU64 seed 8 ||| 1)

/-- `seed_from_u64(n)`. -/
def seedFromU64 (n : UInt64) : Pcg32 := fromSeed (Rng.seedFromU64 n 16)

/-- `next_u32`: the output of the state, then step. -/
@[inline] def nextU32 (s : Pcg32) : UInt32 × Pcg32 :=
  let x := ((s.state >>> 18 ^^^ s.state) >>> 27).toUInt32
  let rot := (s.state >>> 59).toUInt32
  (x >>> rot ||| x <<< ((32 - rot) % 32), { s with state := s.state * multiplier + s.increment })

/-- `advance(delta)`: as `delta` steps. -/
def advance (s : Pcg32) (delta : UInt64) : Pcg32 :=
  { s with state :=
    (lcgAdvance 64 multiplier.toNat s.increment.toNat s.state.toNat delta.toNat).toUInt64 }

instance : Rng Pcg32 where
  nextU32 := nextU32
  nextU64 := Rng.next64Via32 nextU32
  fillBytes := Rng.fillBytesVia32 nextU32

end Pcg32

/-- The XSL RR output function of 128-bit states. -/
@[inline] def xslRR (state : Nat) : UInt64 :=
  let x := (state >>> 64).toUInt64 ^^^ state.toUInt64
  let rot := (state >>> 122).toUInt64
  x >>> rot ||| x <<< ((64 - rot) % 64)

/-- `Pcg64`: a 128-bit LCG with the XSL RR output function. -/
structure Pcg64 where
  /-- The state, below `2 ^ 128`. -/
  state : Nat
  /-- The increment, odd and below `2 ^ 128`. -/
  increment : Nat
  deriving Inhabited, BEq, Repr

namespace Pcg64

/-- The multiplier `0x2360ED051FC65DA44385DF649FCCF645`. -/
def multiplier : Nat := 0x2360ED051FC65DA44385DF649FCCF645

/-- One step. -/
@[inline] def step (s : Pcg64) : Pcg64 :=
  { s with state := (s.state * multiplier + s.increment) % 2 ^ 128 }

/-- `from_state_incr`: add the increment to the state, then step. -/
def fromStateIncr (state increment : Nat) : Pcg64 :=
  step ⟨(state + increment) % 2 ^ 128, increment % 2 ^ 128⟩

/-- `new(state, stream)`. -/
def new (state stream : Nat) : Pcg64 := fromStateIncr state (2 * stream % 2 ^ 128 + 1)

/-- `from_seed(seed)`: the state and increment from the four little endian words of `seed`. -/
def fromSeed (seed : ByteArray) : Pcg64 :=
  fromStateIncr ((Rng.readU64 seed 8).toNat * 2 ^ 64 + (Rng.readU64 seed 0).toNat)
    ((Rng.readU64 seed 24).toNat * 2 ^ 64 + ((Rng.readU64 seed 16) ||| 1).toNat)

/-- `seed_from_u64(n)`. -/
def seedFromU64 (n : UInt64) : Pcg64 := fromSeed (Rng.seedFromU64 n 32)

/-- `next_u64`: step, then the output of the state. -/
@[inline] def nextU64 (s : Pcg64) : UInt64 × Pcg64 :=
  let s := s.step
  (xslRR s.state, s)

/-- `advance(delta)`: as `delta` steps. -/
def advance (s : Pcg64) (delta : Nat) : Pcg64 :=
  { s with state := lcgAdvance 128 multiplier s.increment s.state (delta % 2 ^ 128) }

instance : Rng Pcg64 where
  nextU32 s := let (x, s) := nextU64 s; (x.toUInt32, s)
  nextU64 := nextU64
  fillBytes := Rng.fillBytesVia64 nextU64

end Pcg64

/-- `Pcg64Mcg`: a 128-bit multiplicative generator with the XSL RR output function. -/
structure Pcg64Mcg where
  /-- The state, odd and below `2 ^ 128`. -/
  state : Nat
  deriving Inhabited, BEq, Repr

namespace Pcg64Mcg

/-- `new(state)`: the state made odd. -/
def new (state : Nat) : Pcg64Mcg := ⟨state % 2 ^ 128 ||| 1⟩

/-- `from_seed(seed)`: the state from the two little endian words of `seed`. -/
def fromSeed (seed : ByteArray) : Pcg64Mcg :=
  new ((Rng.readU64 seed 8).toNat * 2 ^ 64 + (Rng.readU64 seed 0).toNat)

/-- `seed_from_u64(n)`. -/
def seedFromU64 (n : UInt64) : Pcg64Mcg := fromSeed (Rng.seedFromU64 n 16)

/-- `next_u64`: step, then the output of the state. -/
@[inline] def nextU64 (s : Pcg64Mcg) : UInt64 × Pcg64Mcg :=
  let state := s.state * Pcg64.multiplier % 2 ^ 128
  (xslRR state, ⟨state⟩)

/-- `advance(delta)`: as `delta` steps. -/
def advance (s : Pcg64Mcg) (delta : Nat) : Pcg64Mcg :=
  ⟨lcgAdvance 128 Pcg64.multiplier 0 s.state (delta % 2 ^ 128)⟩

instance : Rng Pcg64Mcg where
  nextU32 s := let (x, s) := nextU64 s; (x.toUInt32, s)
  nextU64 := nextU64
  fillBytes := Rng.fillBytesVia64 nextU64

end Pcg64Mcg

/-- `Pcg64Dxsm`: a 128-bit LCG with a 64-bit multiplier and the DXSM output function. -/
structure Pcg64Dxsm where
  /-- The state, below `2 ^ 128`. -/
  state : Nat
  /-- The increment, odd and below `2 ^ 128`. -/
  increment : Nat
  deriving Inhabited, BEq, Repr

namespace Pcg64Dxsm

/-- The multiplier `15750249268501108917`. -/
def multiplier : UInt64 := 15750249268501108917

/-- One step. -/
@[inline] def step (s : Pcg64Dxsm) : Pcg64Dxsm :=
  { s with state := (s.state * multiplier.toNat + s.increment) % 2 ^ 128 }

/-- `from_state_incr`: add the increment to the state, then step. -/
def fromStateIncr (state increment : Nat) : Pcg64Dxsm :=
  step ⟨(state + increment) % 2 ^ 128, increment % 2 ^ 128⟩

/-- `new(state, stream)`. -/
def new (state stream : Nat) : Pcg64Dxsm := fromStateIncr state (2 * stream % 2 ^ 128 + 1)

/-- `from_seed(seed)`: the state and increment from the four little endian words of `seed`. -/
def fromSeed (seed : ByteArray) : Pcg64Dxsm :=
  fromStateIncr ((Rng.readU64 seed 8).toNat * 2 ^ 64 + (Rng.readU64 seed 0).toNat)
    ((Rng.readU64 seed 24).toNat * 2 ^ 64 + ((Rng.readU64 seed 16) ||| 1).toNat)

/-- `seed_from_u64(n)`. -/
def seedFromU64 (n : UInt64) : Pcg64Dxsm := fromSeed (Rng.seedFromU64 n 32)

/-- `next_u64`: the DXSM output of the state, then step. -/
@[inline] def nextU64 (s : Pcg64Dxsm) : UInt64 × Pcg64Dxsm :=
  let lo := s.state.toUInt64 ||| 1
  let hi := (s.state >>> 64).toUInt64
  let hi := hi ^^^ hi >>> 32
  let hi := hi * multiplier
  let hi := hi ^^^ hi >>> 48
  (hi * lo, s.step)

/-- `advance(delta)`: as `delta` steps. -/
def advance (s : Pcg64Dxsm) (delta : Nat) : Pcg64Dxsm :=
  { s with state := lcgAdvance 128 multiplier.toNat s.increment s.state (delta % 2 ^ 128) }

instance : Rng Pcg64Dxsm where
  nextU32 s := let (x, s) := nextU64 s; (x.toUInt32, s)
  nextU64 := nextU64
  fillBytes := Rng.fillBytesVia64 nextU64

end Pcg64Dxsm

end Random.Rust
