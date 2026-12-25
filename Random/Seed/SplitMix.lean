/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.SplitMix
public import Random.Engine.Xoshiro.PlusPlus

public section

/-! # Seeding from SplitMix64

Vigna recommends filling the states of the xoshiro generators with the outputs of SplitMix64 from
a 64-bit seed, since nearby seeds then give unrelated states. `SplitMix64.words seed n` gives those
outputs, and `Xoshiro256PP.ofSplitMix` and `Xoshiro128PP.ofSplitMix` fill states with them, the
latter with the low and high halves of two outputs. This is Rust's `seed_from_u64` for
`Xoshiro256PlusPlus` and `Xoshiro128PlusPlus`.

Sample usage:
```
import Random.Seed.SplitMix

open Random.Xoshiro

#eval (Xoshiro256PP.ofSplitMix 0).next.1 -- 5987356902031041503
```
-/

namespace Random

/-- The first `n` outputs of SplitMix64 from `seed`, with the default gamma. -/
def SplitMix64.words (seed : UInt64) (n : Nat) : Array UInt64 := Id.run do
  let mut s : SplitMix64 := { state := seed }
  let mut out := Array.emptyWithCapacity n
  for _ in [0:n] do
    let (x, s') := s.next
    s := s'
    out := out.push x
  return out

/-- The xoshiro256++ state of four outputs of SplitMix64 from `seed`. -/
def Xoshiro.Xoshiro256PP.ofSplitMix (seed : UInt64) : Xoshiro.Xoshiro256PP :=
  let w := SplitMix64.words seed 4
  ⟨w[0]!, w[1]!, w[2]!, w[3]!⟩

/-- The xoshiro128++ state of two outputs of SplitMix64 from `seed`, low halves first. -/
def Xoshiro.Xoshiro128PP.ofSplitMix (seed : UInt64) : Xoshiro.Xoshiro128PP :=
  let w := SplitMix64.words seed 2
  ⟨w[0]!.toUInt32, (w[0]! >>> 32).toUInt32, w[1]!.toUInt32, (w[1]! >>> 32).toUInt32⟩

end Random
