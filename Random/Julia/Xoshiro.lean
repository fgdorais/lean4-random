/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Julia.SeedHasher

public section

/-! # Julia's `Xoshiro`

`Random.Julia.Xoshiro` reproduces Julia's default generator `Xoshiro`, which is Xoshiro256++ of
Blackman and Vigna, and also the task-local default generator after `Random.seed!(seed)`:
`Xoshiro.new seed` is `Xoshiro(seed)`, whose state is the four little endian 64-bit words of the
SHA-256 hash of the seed. `jump128` and `jump192` are Julia's `jump_128` and `jump_192`.

Julia's state has a fifth word, which only seeds the generators of new tasks; it is left out.

This follows `stdlib/Random/src/Xoshiro.jl` of Julia 1.11 and later.

Sample usage:
```
import Random.Julia.Xoshiro

open Random.Julia

#eval (Xoshiro.new 42).next.1 -- 11609368420648930672
```
-/

namespace Random.Julia

/-- Julia's `Xoshiro`: the Xoshiro256++ generator. -/
structure Xoshiro where
  /-- The state. -/
  s0 : UInt64
  /-- The state. -/
  s1 : UInt64
  /-- The state. -/
  s2 : UInt64
  /-- The state. -/
  s3 : UInt64
  deriving Inhabited, BEq, Repr

namespace Xoshiro

/-- The little endian 64-bit word at the byte `i` of `b`. -/
private def readU64 (b : ByteArray) (i : Nat) : UInt64 :=
  (List.range 8).foldr (fun j w => w <<< 8 ||| (b.get! (i + j)).toUInt64) 0

/-- `Xoshiro(seed)` and `Random.seed!(seed)`: the state from `SeedHasher(seed)`. -/
def new (seed : Seed) : Xoshiro :=
  let b := seedBytes seed
  ⟨readU64 b 0, readU64 b 8, readU64 b 16, readU64 b 24⟩

/-- One step of the state. -/
@[inline] def step (x : Xoshiro) : Xoshiro :=
  let t := x.s1 <<< 17
  let s2 := x.s2 ^^^ x.s0
  let s3 := x.s3 ^^^ x.s1
  let s1 := x.s1 ^^^ s2
  let s0 := x.s0 ^^^ s3
  ⟨s0, s1, s2 ^^^ t, s3 <<< 45 ||| s3 >>> 19⟩

/-- The output of the state. -/
@[inline] def output (x : Xoshiro) : UInt64 :=
  let t := x.s0 + x.s3
  (t <<< 23 ||| t >>> 41) + x.s0

/-- `rand(rng, UInt64)`: the output, then step. -/
@[inline] def next (x : Xoshiro) : UInt64 × Xoshiro := (x.output, x.step)

/-- The jump by the polynomial `j`. -/
def jump (j : List UInt64) (x : Xoshiro) : Xoshiro := Id.run do
  let mut acc : Xoshiro := ⟨0, 0, 0, 0⟩
  let mut s := x
  for w in j do
    for b in [0:64] do
      if w >>> b.toUInt64 &&& 1 = 1 then
        acc := ⟨acc.s0 ^^^ s.s0, acc.s1 ^^^ s.s1, acc.s2 ^^^ s.s2, acc.s3 ^^^ s.s3⟩
      s := s.step
  return acc

/-- `jump_128!(rng)`: as `2 ^ 128` steps. -/
def jump128 (x : Xoshiro) : Xoshiro :=
  jump [0x180ec6d33cfd0aba, 0xd5a61266f0c9392c, 0xa9582618e03fc9aa, 0x39abdc4529b1661c] x

/-- `jump_192!(rng)`: as `2 ^ 192` steps. -/
def jump192 (x : Xoshiro) : Xoshiro :=
  jump [0x76e15d3efefdcbbf, 0xc5004e441c522fb3, 0x77710069854ee241, 0x39109bb02acbe635] x

end Xoshiro

end Random.Julia
