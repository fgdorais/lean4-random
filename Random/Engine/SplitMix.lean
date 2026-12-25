/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine

public section

/-! # SplitMix64

The SplitMix64 generator of Steele, Lea and Flood: a Weyl sequence `state + k * gamma` with an odd
`gamma`, hashed by a 64-bit mixing function. With the default `gamma = 0x9e3779b97f4a7c15`, it
agrees with Vigna's `splitmix64.c`, which is the recommended way to fill the states of the xoshiro
generators from a 64-bit seed (as in Rust's `seed_from_u64` for `SmallRng`). Java's
`SplittableRandom` uses the same mixing function with other gammas.

Sample usage:
```
import Random.Engine.SplitMix

open Random

#eval ({ state := 0 } : SplitMix64).next.1 -- 16294208416658607535
```

### References:

- Steele, Guy L.; Lea, Doug and Flood, Christine H. (2014),
  [**Fast splittable pseudorandom number generators**](https://doi.org/10.1145/2714064.2660195),
  OOPSLA 2014, 453-472.

- Vigna, Sebastiano, [**splitmix64.c**](https://prng.di.unimi.it/splitmix64.c).
-/

namespace Random

/-- SplitMix64 generator state. -/
structure SplitMix64 where
  /-- The current value of the Weyl sequence. -/
  state : UInt64
  /-- The increment of the Weyl sequence, odd. -/
  gamma : UInt64 := 0x9e3779b97f4a7c15
deriving Inhabited, BEq, Repr

namespace SplitMix64

/-- The mixing function, Stafford's variant 13 of the MurmurHash3 finalizer. -/
@[inline] def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ z >>> 30) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ z >>> 27) * 0x94d049bb133111eb
  z ^^^ z >>> 31

/-- Add `gamma` to the state, then output the mix of the new state. -/
@[inline] def next (s : SplitMix64) : UInt64 × SplitMix64 :=
  let state := s.state + s.gamma
  (mix state, { s with state })

instance : Std.Stream SplitMix64 UInt64 where
  next? s := s.next

instance : Engine SplitMix64 UInt64 where
  next := next
  toNat := UInt64.toNat
  min := 0
  max := 0xffffffffffffffff

end SplitMix64

end Random
