/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.LaggedFibonacci
public import Random.Engine.LinearCongruential.Rand48
public import Random.Uniform.Float

public section

/-! # The C library's `rand` and `drand48` on Linux

`Random.Glibc.Rand` reproduces `rand`, `srand`, `random` and `srandom` of the GNU C library glibc,
which share one additive lagged Fibonacci generator with 31 words of state (`TYPE_3`), the
`glibc_random` configuration of `Random.Engine.LaggedFibonacci`; `random` drops the low bit of its
outputs. `Random.Glibc.Drand48` reproduces `drand48`, `lrand48`, `mrand48` and `srand48`, which
use the 48-bit linear congruential generator `Rand48` of `Random.Engine.LinearCongruential`. From
the same seed, they give the same values as glibc.

The C standard doesn't specify `rand`, so other C libraries, such as those of macOS or Windows,
give other values; `drand48` is specified by POSIX.

Sample usage:
```
import Random.Compat.Glibc

open Random.Glibc

#eval (Rand.srand 1).rand.1 -- 1804289383
```
-/

namespace Random.Glibc

/-- The state of glibc's `random`. -/
abbrev Rand := LaggedFibonacci.State LaggedFibonacci.glibc_random

namespace Rand

/-- `random()`: the next output without its low bit, a number below `2 ^ 31`. -/
@[inline] def random (r : Rand) : UInt32 × Rand :=
  let (x, r) := LaggedFibonacci.State.next r
  ((x >>> 1).toNat.toUInt32, r)

/-- `rand()`: the same as `random()`. -/
@[inline] def rand (r : Rand) : UInt32 × Rand := r.random

/-- `srandom(seed)` and `srand(seed)`: the 31 words from `seed` (or `1` for `0`) by the minimal
standard generator with signed arithmetic, then 310 steps. -/
def srandom (seed : UInt32) : Rand := Id.run do
  let seed := if seed = 0 then 1 else seed
  let mut w : Int := if seed ≥ 0x80000000 then (seed.toNat : Int) - 2 ^ 32 else seed.toNat
  let mut st : Array Int := #[w]
  for _ in [1:31] do
    let hi := w.tdiv 127773
    let lo := w.tmod 127773
    w := 16807 * lo - 2836 * hi
    if w < 0 then w := w + 2147483647
    st := st.push w
  let r : Rand := ⟨.ofFn fun i => .ofInt 32 st[i]!, ⟨3, by decide⟩⟩
  return LaggedFibonacci.State.update r 310

/-- `srand(seed)`: the same as `srandom(seed)`. -/
def srand (seed : UInt32) : Rand := srandom seed

/-- The state before any call of `srand`, as `srand(1)`. -/
def init : Rand := srandom 1

end Rand

/-- The state of `drand48`. -/
abbrev Drand48 := LinearCongruential.Rand48

namespace Drand48

/-- `srand48(seed)`: the 32 low bits of `seed` followed by `0x330E`. -/
def srand48 (seed : UInt64) : Drand48 := .init ((seed &&& 0xffffffff) <<< 16 ||| 0x330E)

/-- `seed48(seed16v)`: the state of the three 16-bit words of `seed16v`, least significant first.
It also restores the multiplier and the increment that `lcong48` can change, which aren't supported
here. -/
def seed48 (seed16v : Vector UInt16 3) : Drand48 :=
  .init (seed16v[0].toUInt64 ||| seed16v[1].toUInt64 <<< 16 ||| seed16v[2].toUInt64 <<< 32)

/-- The three 16-bit words of the state, least significant first, as `seed48` returns those of the
state before it. -/
def getSeed48 (s : Drand48) : Vector UInt16 3 :=
  #v[s.value.toUInt16, (s.value >>> 16).toUInt16, (s.value >>> 32).toUInt16]

/-- The state before any call of `srand48`: `0x1234ABCD330E`. -/
def init : Drand48 := LinearCongruential.Rand48.init

/-- `drand48()`: the new state over `2 ^ 48`. -/
def drand48 (s : Drand48) : Float × Drand48 :=
  let (x, s) := LinearCongruential.Rand48.next s
  (Uniform.dyadic x.toNat 48, s)

/-- `lrand48()`: the high 31 bits of the new state. -/
def lrand48 (s : Drand48) : UInt32 × Drand48 :=
  let (x, s) := LinearCongruential.Rand48.next s
  ((x >>> 17).toUInt32, s)

/-- `mrand48()`: the high 32 bits of the new state, signed. -/
def mrand48 (s : Drand48) : Int × Drand48 :=
  let (x, s) := LinearCongruential.Rand48.next s
  let y := (x >>> 16).toNat
  (if y ≥ 2 ^ 31 then (y : Int) - 2 ^ 32 else y, s)

end Drand48

end Random.Glibc
