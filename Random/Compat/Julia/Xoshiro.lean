/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.Xoshiro.PlusPlus
public import Random.Seed.SHA2

public section

/-! # Julia's `Xoshiro`

`Random.Julia.Xoshiro` reproduces Julia's default generator `Xoshiro`, which is Xoshiro256++ of
Blackman and Vigna, `Xoshiro.Xoshiro256PP` of `Random.Engine.Xoshiro`, and also the task-local
default generator after `Random.seed!(seed)`: `Xoshiro.new seed` is `Xoshiro(seed)`, whose state is
the four little endian 64-bit words of the SHA-256 hash of the seed, as Julia's `SeedHasher` makes
it from an integer, an array of words or a string. `jump128` and `jump192` are Julia's `jump_128`
and `jump_192`, the `jump` and `longJump` of Xoshiro256++.

Julia's state has a fifth word, which only seeds the generators of new tasks; it is left out.

This follows `stdlib/Random/src/Xoshiro.jl` and `stdlib/Random/src/RNGs.jl` of Julia 1.11 and
later.

Sample usage:
```
import Random.Compat.Julia.Xoshiro

open Random.Julia

#eval (Xoshiro.new 42).next.1 -- 11609368420648930672
```
-/

namespace Random.Julia

/-- A seed of Julia's `Random.seed!`: an integer, an array of 32-bit or 64-bit words, or a
string. -/
inductive Seed where
  /-- An integer. -/
  | int (n : Int)
  /-- An array of 32-bit words, as `UInt32[...]`. -/
  | words32 (a : Array UInt32)
  /-- An array of 64-bit words, as `UInt64[...]`. -/
  | words64 (a : Array UInt64)
  /-- A string. -/
  | string (s : String)

instance : OfNat Seed n := ⟨.int n⟩
instance : Coe Int Seed := ⟨.int⟩
instance : Coe String Seed := ⟨.string⟩

/-- Push the `k` low bytes of `x`, least significant first. -/
private def pushLE (b : ByteArray) (x : Nat) (k : Nat) : ByteArray :=
  (List.range k).foldl (fun b i => b.push (x >>> (8 * i)).toUInt8) b

/-- `hash_seed(seed, ctx)`: the bytes that Julia feeds to SHA-256 for `seed`. An integer gives its
32-bit words, least significant first, of `n` or of `~n` followed by the byte `1` if negative; an
array gives its elements as 64-bit words followed by the byte `0x10`; a string gives its UTF-8
bytes, then `4 - size % 4` bytes of that value, then the byte `5`. -/
def hashSeed : Seed → ByteArray
  | .int n =>
    let m := if n < 0 then (-n - 1).toNat else n.toNat
    let b := words m .empty
    if n < 0 then b.push 1 else b
  | .words32 a => (a.foldl (fun b x => pushLE b x.toNat 8) .empty).push 0x10
  | .words64 a => (a.foldl (fun b x => pushLE b x.toNat 8) .empty).push 0x10
  | .string s =>
    let u := s.toUTF8
    let pad := 4 - u.size % 4
    ((List.range pad).foldl (fun b _ => b.push pad.toUInt8) u).push 5
where
  /-- The 32-bit words of `m`, least significant first, at least one. -/
  words (m : Nat) (b : ByteArray) : ByteArray :=
    let b := pushLE b m 4
    if h : m < 2 ^ 32 then b else words (m / 2 ^ 32) b
  termination_by m
  decreasing_by lia

/-- `SeedHasher(seed)`: the first 32 bytes, the SHA-256 digest of `hashSeed seed`. -/
def seedBytes (seed : Seed) : ByteArray := SHA2.sha256 (hashSeed seed)

/-- Julia's `Xoshiro`: the Xoshiro256++ generator. -/
structure Xoshiro where
  /-- The engine. -/
  engine : _root_.Random.Xoshiro.Xoshiro256PP
  deriving Inhabited, BEq, Repr

namespace Xoshiro

/-- The little endian 64-bit word at the byte `i` of `b`. -/
private def readU64 (b : ByteArray) (i : Nat) : UInt64 :=
  (List.range 8).foldr (fun j w => w <<< 8 ||| (b.get! (i + j)).toUInt64) 0

/-- The generator with state `s0`, `s1`, `s2`, `s3`, as `Xoshiro(s0, s1, s2, s3)`. -/
def ofState (s0 s1 s2 s3 : UInt64) : Xoshiro := ⟨⟨s0, s1, s2, s3⟩⟩

/-- `Xoshiro(seed)` and `Random.seed!(seed)`: the state from `SeedHasher(seed)`. -/
def new (seed : Seed) : Xoshiro :=
  let b := seedBytes seed
  ofState (readU64 b 0) (readU64 b 8) (readU64 b 16) (readU64 b 24)

/-- `rand(rng, UInt64)`: the output, then step. -/
@[inline] def next (x : Xoshiro) : UInt64 × Xoshiro := let (r, e) := x.engine.next; (r, ⟨e⟩)

/-- `jump_128!(rng)`: as `2 ^ 128` steps. -/
def jump128 (x : Xoshiro) : Xoshiro := ⟨x.engine.jump⟩

/-- `jump_192!(rng)`: as `2 ^ 192` steps. -/
def jump192 (x : Xoshiro) : Xoshiro := ⟨x.engine.longJump⟩

end Xoshiro

end Random.Julia
