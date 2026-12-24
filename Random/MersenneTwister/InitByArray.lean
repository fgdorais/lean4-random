/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.MersenneTwister.MT19937

public section

/-! # Seeding MT19937 from an array of words

`MT19937.initByArray` is `init_by_array` from the 2002 reference implementation of MT19937 by
Matsumoto and Nishimura. It is how Python's `random.seed`, NumPy's legacy seeding with an array
and many other libraries seed MT19937 from more than 32 bits.

Sample usage:
```
import Random.MersenneTwister.InitByArray

open Random.MersenneTwister

#eval (MT19937.initByArray #[0x123, 0x234, 0x345, 0x456]).next.1 -- 1067595299
```
-/

namespace Random.MersenneTwister.MT19937

/-- Initialization from the words of `key`, as `init_by_array` of the reference implementation.
An empty `key` stands for `#[0]`. -/
def initByArray (key : Array UInt32) : MT19937 :=
  let key := if key.isEmpty then #[0] else key
  let mt := (init 19650218).toVector
  let (mt, i) := mixKey key mt 1 0 (max 624 key.size)
  ofVector (set (mixIndex mt i (624 - 1)) 0 0x80000000) 0
where
  /-- The word at `i`. -/
  get (mt : Vector UInt32 624) (i : Nat) : UInt32 := if h : i < 624 then mt[i] else 0
  /-- Set the word at `i`. -/
  set (mt : Vector UInt32 624) (i : Nat) (x : UInt32) : Vector UInt32 624 :=
    if h : i < 624 then mt.set i x else mt
  /-- Mix the previous word into the word at `i` with the multiplier `a`. -/
  mix (mt : Vector UInt32 624) (i : Nat) (a : UInt32) : UInt32 :=
    let p := get mt (i - 1)
    get mt i ^^^ (p ^^^ p >>> 30) * a
  /-- The next index after `i`; after the last word, the last word is copied to the first. -/
  step (mt : Vector UInt32 624) (i : Nat) : Vector UInt32 624 × Nat :=
    if i + 1 ≥ 624 then (set mt 0 (get mt (624 - 1)), 1) else (mt, i + 1)
  /-- The first loop: `k` steps mixing in the key words, with `j` cycling over `key`. -/
  mixKey (key : Array UInt32) (mt : Vector UInt32 624) (i j : Nat) :
      (k : Nat) → Vector UInt32 624 × Nat
    | 0 => (mt, i)
    | k+1 =>
      let mt := set mt i (mix mt i 1664525 + key[j]! + j.toUInt32)
      let (mt, i) := step mt i
      mixKey key mt i (if j + 1 ≥ key.size then 0 else j + 1) k
  /-- The second loop: `k` steps mixing in the indices. -/
  mixIndex (mt : Vector UInt32 624) (i : Nat) : (k : Nat) → Vector UInt32 624
    | 0 => mt
    | k+1 =>
      let mt := set mt i (mix mt i 1566083941 - i.toUInt32)
      let (mt, i) := step mt i
      mixIndex mt i k

end Random.MersenneTwister.MT19937
