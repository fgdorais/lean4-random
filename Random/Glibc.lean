/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public section

/-! # The C library's `rand` and `drand48` on Linux

`Random.Glibc.Rand` reproduces `rand`, `srand`, `random` and `srandom` of the GNU C library glibc,
which share one additive feedback generator with 31 words of state (`TYPE_3`), and
`Random.Glibc.Drand48` reproduces the 48-bit linear congruential generator of `drand48`, `lrand48`,
`mrand48` and `srand48`. From the same seed, they give the same values as glibc.

The C standard doesn't specify `rand`, so other C libraries, such as those of macOS or Windows,
give other values; `drand48` is specified by POSIX.

Sample usage:
```
import Random.Glibc

open Random.Glibc

#eval (Rand.srand 1).rand.1 -- 1804289383
```
-/

namespace Random.Glibc

/-- The state of glibc's `random`: 31 words and the positions of the two taps. -/
structure Rand where
  /-- The 31 words. -/
  state : Array UInt32
  /-- The front tap. -/
  front : Nat := 3
  /-- The rear tap. -/
  rear : Nat := 0

namespace Rand

/-- One step: add the rear word to the front word, and return it without its low bit. -/
@[inline] def random (r : Rand) : UInt32 × Rand :=
  let x := r.state[r.front]! + r.state[r.rear]!
  (x >>> 1, ⟨r.state.set! r.front x, (r.front + 1) % 31, (r.rear + 1) % 31⟩)

/-- `rand()`: the same as `random()`, a number below `2 ^ 31`. -/
@[inline] def rand (r : Rand) : UInt32 × Rand := r.random

/-- `srandom(seed)` and `srand(seed)`: the 31 words from `seed` (or `1` for `0`) by the minimal
standard generator with signed arithmetic, then 310 steps. -/
def srandom (seed : UInt32) : Rand := Id.run do
  let seed := if seed = 0 then 1 else seed
  let mut w : Int := if seed ≥ 0x80000000 then (seed.toNat : Int) - 2 ^ 32 else seed.toNat
  let mut st : Array UInt32 := #[seed]
  for _ in [1:31] do
    let hi := w.tdiv 127773
    let lo := w.tmod 127773
    w := 16807 * lo - 2836 * hi
    if w < 0 then w := w + 2147483647
    st := st.push (w % 2 ^ 32).toNat.toUInt32
  let mut r : Rand := { state := st }
  for _ in [0:310] do
    r := r.random.2
  return r

/-- `srand(seed)`: the same as `srandom(seed)`. -/
def srand (seed : UInt32) : Rand := srandom seed

/-- The state before any call of `srand`, as `srand(1)`. -/
def init : Rand := srandom 1

end Rand

/-- The state of `drand48`: a 48-bit number. -/
structure Drand48 where
  /-- The state, below `2 ^ 48`. -/
  x : UInt64
  deriving Inhabited, BEq, Repr

namespace Drand48

/-- `srand48(seed)`: the 32 low bits of `seed` followed by `0x330E`. -/
def srand48 (seed : UInt64) : Drand48 := ⟨(seed &&& 0xffffffff) <<< 16 ||| 0x330E⟩

/-- The state before any call of `srand48`: `0x1234ABCD330E`. -/
def init : Drand48 := ⟨0x1234ABCD330E⟩

/-- One step: `x ↦ 0x5DEECE66D * x + 0xB` modulo `2 ^ 48`. -/
@[inline] def step (s : Drand48) : Drand48 := ⟨(0x5DEECE66D * s.x + 0xB) &&& 0xffffffffffff⟩

/-- `drand48()`: the new state over `2 ^ 48`. -/
def drand48 (s : Drand48) : Float × Drand48 :=
  let s := s.step
  (s.x.toFloat * (1.0 / 281474976710656.0), s)

/-- `lrand48()`: the high 31 bits of the new state. -/
def lrand48 (s : Drand48) : UInt32 × Drand48 :=
  let s := s.step
  ((s.x >>> 17).toUInt32, s)

/-- `mrand48()`: the high 32 bits of the new state, signed. -/
def mrand48 (s : Drand48) : Int × Drand48 :=
  let s := s.step
  let y := (s.x >>> 16).toNat
  (if y ≥ 2 ^ 31 then (y : Int) - 2 ^ 32 else y, s)

end Drand48

end Random.Glibc
