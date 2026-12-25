/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine

public section

/-! # Small fast chaotic generators

The SFC64 generator of Chris Doty-Humphrey, from PractRand: three 64-bit words of chaotic state
and a 64-bit counter, which guarantees a period of at least `2 ^ 64`. `SFC64.init` is the reference
seeding from three words, with the counter at `1` and twelve discarded outputs; NumPy's `SFC64`
seeds it so from `SeedSequence`.

Sample usage:
```
import Random.Engine.SFC

open Random

#eval (SFC64.init 1 2 3).next.1 -- 4895842857741926726
```

### References:

- Doty-Humphrey, Chris, [**PractRand**](https://pracrand.sourceforge.net/).
-/

namespace Random

/-- SFC64 generator state. -/
structure SFC64 where
  /-- First word. -/
  a : UInt64
  /-- Second word. -/
  b : UInt64
  /-- Third word. -/
  c : UInt64
  /-- Counter. -/
  w : UInt64
deriving Inhabited, BEq, Repr

namespace SFC64

/-- The output of the current state and the next state. -/
@[inline] def next (s : SFC64) : UInt64 × SFC64 :=
  let t := s.a + s.b + s.w
  (t, ⟨s.b ^^^ s.b >>> 11, s.c + (s.c <<< 3), (s.c <<< 24 ||| s.c >>> 40) + t, s.w + 1⟩)

/-- Update the state by a number of generation steps (default 1). -/
def update (s : SFC64) : (steps : Nat := 1) → SFC64
  | 0 => s
  | steps+1 => s.next.2.update steps

/-- The reference seeding: the words `a`, `b` and `c`, the counter `1`, then twelve steps. -/
def init (a b c : UInt64) : SFC64 := update ⟨a, b, c, 1⟩ 12

instance : Std.Stream SFC64 UInt64 where
  next? s := s.next

instance : Engine SFC64 UInt64 where
  next := next
  toNat := UInt64.toNat
  min := 0
  max := 0xffffffffffffffff

end SFC64

end Random
