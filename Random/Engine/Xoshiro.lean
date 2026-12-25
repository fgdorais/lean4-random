/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine

public section

/-! # Xoshiro generators

Generic implementation of the xoshiro generators of Blackman and Vigna with four words of state:
xoshiro256 on 64-bit words and xoshiro128 on 32-bit words, each with the scramblers `+`, `++` and
`**`. The configurations `xoshiro256pp`, `xoshiro256ss`, `xoshiro256p`, `xoshiro128pp`,
`xoshiro128ss` and `xoshiro128p` agree with the reference implementations, and `State.jump` and
`State.longJump` jump ahead by `2 ^ (2w)` and `2 ^ (3w)` steps for words of `w` bits.

The output is computed from the state before the step, as in the reference implementations. The
state must not be all zero. The generators don't come with a seeding procedure: Vigna recommends
filling the state with SplitMix64, and languages differ on this (see `Random.Seed`).

Xoshiro256++ is the default generator of Julia and Rust's `SmallRng`, and Xoshiro128++ is Rust's
`SmallRng` on 32-bit platforms. `Random.Engine.Xoshiro.PlusPlus` has fast versions of both.

Sample usage:
```
import Random.Engine.Xoshiro

open Random.Xoshiro

#eval (State.ofVector (cfg := xoshiro256pp) #v[1, 2, 3, 4]).next.1.toNat -- 41943041
```

### References:

- Blackman, David and Vigna, Sebastiano (2021),
  [**Scrambled linear pseudorandom number generators**](https://doi.org/10.1145/3460772),
  ACM Trans. Math. Softw. 47, No. 4, 1-32.

- Vigna, Sebastiano, [**xoshiro / xoroshiro generators and the PRNG shootout**](
  https://prng.di.unimi.it/).
-/

namespace Random.Xoshiro

/-- The scramblers of xoshiro generators, which compute an output from the state `s`. -/
inductive Scrambler where
  /-- `s[0] + s[3]`. -/
  | plus
  /-- `rotl(s[0] + s[3], r) + s[0]`. -/
  | plusPlus (r : Nat)
  /-- `rotl(s[1] * 5, 7) * 9`. -/
  | starStar
deriving Inhabited, BEq, Repr

/-- Xoshiro generator configuration with four words of state. -/
structure Config where
  /-- Word size. -/
  wordSize : Nat
  /-- Shift of the linear engine (`a`). -/
  shift : Nat
  /-- Rotation of the linear engine (`b`). -/
  rotation : Nat
  /-- Scrambler. -/
  scrambler : Scrambler
  /-- The polynomial of `jump`, as words, least significant first. -/
  jumpPoly : List Nat
  /-- The polynomial of `longJump`, as words, least significant first. -/
  longJumpPoly : List Nat

/-- Xoshiro generator state: four words, not all zero. -/
structure State (cfg : Config) where
  /-- The four words. -/
  data : Vector (BitVec cfg.wordSize) 4

namespace State
variable {cfg : Config}

/-- The state with the given words. -/
@[expose] def ofVector (v : Vector (BitVec cfg.wordSize) 4) : State cfg := ⟨v⟩

/-- The output of the scrambler on the current state. -/
@[expose] def output (s : State cfg) : BitVec cfg.wordSize :=
  match cfg.scrambler with
  | .plus => s.data[0] + s.data[3]
  | .plusPlus r => (s.data[0] + s.data[3]).rotateLeft r + s.data[0]
  | .starStar => (s.data[1] * 5).rotateLeft 7 * 9

/-- One step of the linear engine. -/
@[expose] def step (s : State cfg) : State cfg :=
  let t := s.data[1] <<< cfg.shift
  let s2 := s.data[2] ^^^ s.data[0]
  let s3 := s.data[3] ^^^ s.data[1]
  let s1 := s.data[1] ^^^ s2
  let s0 := s.data[0] ^^^ s3
  ⟨#v[s0, s1, s2 ^^^ t, s3.rotateLeft cfg.rotation]⟩

/-- The output of the current state and the next state. -/
@[expose] protected def next (s : State cfg) : BitVec cfg.wordSize × State cfg :=
  (s.output, s.step)

/-- Update the state by a number of generation steps (default 1). -/
@[expose] protected def update (s : State cfg) : (steps : Nat := 1) → State cfg
  | 0 => s
  | steps+1 => s.step.update steps

/-- Jump ahead by the polynomial `poly`, whose words are least significant first: the sum of the
states `s.update i` for the bits `i` of `poly`. -/
@[expose] def jumpBy (s : State cfg) (poly : List Nat) : State cfg := Id.run do
  let mut acc : Vector (BitVec cfg.wordSize) 4 := .replicate 4 0
  let mut s := s
  for w in poly do
    for b in [0:cfg.wordSize] do
      if w.testBit b then acc := acc.zipWith (· ^^^ ·) s.data
      s := s.step
  return ⟨acc⟩

/-- `jump()`: jump ahead by `2 ^ (2w)` steps for words of `w` bits. -/
@[expose] def jump (s : State cfg) : State cfg := s.jumpBy cfg.jumpPoly

/-- `long_jump()`: jump ahead by `2 ^ (3w)` steps for words of `w` bits. -/
@[expose] def longJump (s : State cfg) : State cfg := s.jumpBy cfg.longJumpPoly

end State

instance (cfg) : Std.Stream (State cfg) (BitVec cfg.wordSize) where
  next? s := s.next

instance (cfg) : Engine (State cfg) (BitVec cfg.wordSize) where
  next := State.next
  toNat := BitVec.toNat
  min := 0
  max := .allOnes _

/-- Configuration of xoshiro256 with the scrambler `sc`. -/
@[expose] def xoshiro256 (sc : Scrambler) : Config where
  wordSize := 64
  shift := 17
  rotation := 45
  scrambler := sc
  jumpPoly := [0x180ec6d33cfd0aba, 0xd5a61266f0c9392c, 0xa9582618e03fc9aa, 0x39abdc4529b1661c]
  longJumpPoly := [0x76e15d3efefdcbbf, 0xc5004e441c522fb3, 0x77710069854ee241, 0x39109bb02acbe635]

/-- Configuration of xoshiro128 with the scrambler `sc`. -/
@[expose] def xoshiro128 (sc : Scrambler) : Config where
  wordSize := 32
  shift := 9
  rotation := 11
  scrambler := sc
  jumpPoly := [0x8764000b, 0xf542d2d3, 0x6fa035c3, 0x77f2db5b]
  longJumpPoly := [0xb523952e, 0x0b6f099f, 0xccf5a0ef, 0x1c580662]

/-- Configuration of xoshiro256++. -/
@[expose] def xoshiro256pp : Config := xoshiro256 (.plusPlus 23)

/-- Configuration of xoshiro256**. -/
@[expose] def xoshiro256ss : Config := xoshiro256 .starStar

/-- Configuration of xoshiro256+. -/
@[expose] def xoshiro256p : Config := xoshiro256 .plus

/-- Configuration of xoshiro128++. -/
@[expose] def xoshiro128pp : Config := xoshiro128 (.plusPlus 7)

/-- Configuration of xoshiro128**. -/
@[expose] def xoshiro128ss : Config := xoshiro128 .starStar

/-- Configuration of xoshiro128+. -/
@[expose] def xoshiro128p : Config := xoshiro128 .plus

end Random.Xoshiro
