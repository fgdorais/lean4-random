/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Distribution.Normal
public import Random.Engine.LinearCongruential.Rand48
public import Random.Sample.Shuffle
public import Random.Uniform.Float
public import Random.Uniform.Int

public section

/-! # Java's `java.util.Random`

`Random.Java.Random` reproduces Java's `java.util.Random`: from the same seed, its functions give
the same values as the Java methods of the same names, in the same order. Java's `int` and `long`
results are `Int32` and `Int64`, and its `float` results are `Float32`.

The generator is the linear congruential generator `x ↦ 0x5DEECE66D x + 0xB` modulo `2⁴⁸`, which
is `rand48` of `Random.Engine.LinearCongruential`, whose outputs are the high bits of the state.
`Random.new seed` is `new Random(seed)`, which starts from `seed ^ 0x5DEECE66D`.

The methods follow OpenJDK 21 (`java/util/Random.java` and
`jdk/internal/util/random/RandomSupport.java`). Those of Java 1.0 to 1.2 have not changed since;
`nextInt(origin, bound)`, `nextLong(bound)`, `nextLong(origin, bound)`, `nextDouble(bound)` and
`nextDouble(origin, bound)` came with Java 17. `nextGaussian` calls `StrictMath.log`, which is
fdlibm's `log`; it is ported here as `strictLog`, so that `nextGaussian` agrees with Java on every
platform.

Sample usage:
```
import Random.Compat.Java

open Random.Java

#eval (Random.new 42).nextInt.1 -- -1170105035
#eval (Random.new 42).nextIntBelow 10 |>.1 -- 0
```
-/

namespace Random.Java

/-- The state of Java's `java.util.Random`: a 48-bit seed and the second value of the last pair of
normal deviates of `nextGaussian`, if it hasn't been used yet. -/
structure Random where
  /-- The 48-bit generator. -/
  lcg : LinearCongruential.Rand48
  /-- The next value of `nextGaussian`, if any. -/
  nextNextGaussian : Option Float := none

namespace Random

/-- The multiplier `0x5DEECE66D`. -/
@[inline] def multiplier : UInt64 := 0x5DEECE66D

/-- `new Random(seed)` and `setSeed(seed)`: the seed is `(seed ^ 0x5DEECE66D) & (2⁴⁸ - 1)`. -/
def new (seed : Int64) : Random := ⟨.init (seed.toUInt64 ^^^ multiplier), none⟩

/-- The random generator with the private fields `seed` (the low 48 bits of `seed`),
`nextNextGaussian` and `haveNextNextGaussian`, which Java serializes, with `nextNextGaussian =
some x` when `haveNextNextGaussian` and `none` otherwise. Unlike `new`, this doesn't scramble
`seed`. -/
def ofState (seed : UInt64) (nextNextGaussian : Option Float := none) : Random :=
  ⟨.init seed, nextNextGaussian⟩

/-- The private fields `seed` and `nextNextGaussian`: see `ofState`. -/
def toState (s : Random) : UInt64 × Option Float := (s.lcg.value, s.nextNextGaussian)

instance : Inhabited Random := ⟨new 0⟩

/-- `next(bits)`: one step of the generator, returning the high `bits` bits of the new 48-bit seed,
for `1 ≤ bits ≤ 32`, as a 32-bit integer. -/
@[inline] def next (s : Random) (bits : Nat) : Int32 × Random :=
  let (x, lcg) := s.lcg.next
  ((x >>> (48 - bits).toUInt64).toUInt32.toInt32, { s with lcg })

/-- `nextInt()`: 32 random bits as an integer. -/
def nextInt (s : Random) : Int32 × Random := s.next 32

/-- `nextInt(bound)`: an integer from `0` up to `bound`, excluded, by rejecting the over-represented
values of `next(31) % bound`; when `bound` is a power of `2`, the high bits of `next(31)`. Java
requires `bound > 0`. -/
def nextIntBelow (s : Random) (bound : Int32) : Int32 × Random :=
  if bound &&& (bound - 1) == 0 then
    let (r, s) := s.next 31
    (((bound.toInt64 * r.toInt64) >>> 31).toInt32, s)
  else
    let (r, s) := Uniform.modulo (fun s => let (x, s) := s.next 31; (x.toNatClampNeg, s)) 31
      bound.toNatClampNeg s
    (r.toInt32, s)

/-- `nextLong()`: `(next(32) << 32) + next(32)`, where the second `next(32)` is sign extended. -/
def nextLong (s : Random) : Int64 × Random :=
  let (a, s) := s.next 32
  let (b, s) := s.next 32
  ((a.toInt64 <<< 32) + b.toInt64, s)

/-- The logical right shift `x >>> 1` of a 32-bit integer. -/
@[inline] private def ushr1 (x : Int32) : Int32 := (x.toUInt32 >>> 1).toInt32

/-- The logical right shift `x >>> 1` of a 64-bit integer. -/
@[inline] private def ushr1L (x : Int64) : Int64 := (x.toUInt64 >>> 1).toInt64

/-- `nextInt(origin, bound)` (Java 17): an integer from `origin` up to `bound`, excluded, drawn from
`nextInt()` as in `RandomSupport.boundedNextInt`. It is `nextInt()` if `origin ≥ bound`, where Java
throws an exception. -/
def nextIntRange (s : Random) (origin bound : Int32) : Int32 × Random :=
  let (r, s) := s.nextInt
  if origin < bound then
    let n := bound - origin
    let m := n - 1
    if n &&& m == 0 then ((r &&& m) + origin, s)
    else if n > 0 then
      let (r, s) := loop n s (ushr1 r)
      (r + origin, s)
    else outside s r
  else (r, s)
where
  /-- Draw until accepted, for a positive range size `n`. -/
  loop (n : Int32) (s : Random) (u : Int32) : Int32 × Random :=
    let r := u % n
    if u + (n - 1) - r < 0 then
      let (u, s) := s.nextInt
      loop n s (ushr1 u)
    else (r, s)
  partial_fixpoint
  /-- Draw until in range, when the range size doesn't fit. -/
  outside (s : Random) (r : Int32) : Int32 × Random :=
    if r < origin || r ≥ bound then
      let (r, s) := s.nextInt
      outside s r
    else (r, s)
  partial_fixpoint

/-- `nextLong(bound)` (Java 17): a long integer from `0` up to `bound`, excluded, drawn from
`nextLong()` as in `RandomSupport.boundedNextLong`. Java requires `bound > 0`. -/
def nextLongBelow (s : Random) (bound : Int64) : Int64 × Random :=
  let (r, s) := s.nextLong
  let m := bound - 1
  if bound &&& m == 0 then (r &&& m, s) else loop s (ushr1L r)
where
  /-- Draw until accepted. -/
  loop (s : Random) (u : Int64) : Int64 × Random :=
    let r := u % bound
    if u + (bound - 1) - r < 0 then
      let (u, s) := s.nextLong
      loop s (ushr1L u)
    else (r, s)
  partial_fixpoint

/-- `nextLong(origin, bound)` (Java 17): a long integer from `origin` up to `bound`, excluded, drawn
from `nextLong()` as in `RandomSupport.boundedNextLong`. It is `nextLong()` if `origin ≥ bound`,
where Java throws an exception. -/
def nextLongRange (s : Random) (origin bound : Int64) : Int64 × Random :=
  let (r, s) := s.nextLong
  if origin < bound then
    let n := bound - origin
    let m := n - 1
    if n &&& m == 0 then ((r &&& m) + origin, s)
    else if n > 0 then
      let (r, s) := loop n s (ushr1L r)
      (r + origin, s)
    else outside s r
  else (r, s)
where
  /-- Draw until accepted, for a positive range size `n`. -/
  loop (n : Int64) (s : Random) (u : Int64) : Int64 × Random :=
    let r := u % n
    if u + (n - 1) - r < 0 then
      let (u, s) := s.nextLong
      loop n s (ushr1L u)
    else (r, s)
  partial_fixpoint
  /-- Draw until in range, when the range size doesn't fit. -/
  outside (s : Random) (r : Int64) : Int64 × Random :=
    if r < origin || r ≥ bound then
      let (r, s) := s.nextLong
      outside s r
    else (r, s)
  partial_fixpoint

/-- `nextBoolean()`: `next(1) != 0`. -/
def nextBoolean (s : Random) : Bool × Random :=
  let (x, s) := s.next 1
  (x != 0, s)

/-- `nextFloat()`: `next(24)` times `2⁻²⁴`. -/
def nextFloat (s : Random) : Float32 × Random :=
  let (x, s) := s.next 24
  (x.toUInt32.toFloat32 * (1.0 / 16777216.0), s)

/-- `nextDouble()`: `(next(26) << 27) + next(27)` times `2⁻⁵³`. -/
def nextDouble (s : Random) : Float × Random :=
  let (a, s) := s.next 26
  let (b, s) := s.next 27
  (Uniform.dyadic (a.toNatClampNeg * 2 ^ 27 + b.toNatClampNeg) 53, s)

/-- `Math.nextDown(x)`: the largest float below `x`, for finite `x`. -/
private def nextDown (x : Float) : Float :=
  if x == 0.0 then -Float.ofBits 1
  else if x > 0.0 then Float.ofBits (x.toBits - 1) else Float.ofBits (x.toBits + 1)

/-- `nextDouble(bound)` (Java 17): `nextDouble() * bound`, corrected to stay below `bound`. -/
def nextDoubleBelow (s : Random) (bound : Float) : Float × Random :=
  let (r, s) := s.nextDouble
  let r := r * bound
  (if r ≥ bound then nextDown bound else r, s)

/-- `nextDouble(origin, bound)` (Java 17): `nextDouble()` scaled to the range from `origin` up to
`bound`, corrected to stay below `bound`. It is `nextDouble()` if `origin ≥ bound`, where Java
throws an exception. -/
def nextDoubleRange (s : Random) (origin bound : Float) : Float × Random :=
  let (r, s) := s.nextDouble
  if origin < bound then
    let r := if bound - origin < Float.inf then r * (bound - origin) + origin
      else let h := 0.5 * origin; (r * (0.5 * bound - h) + h) * 2.0
    (if r ≥ bound then nextDown bound else r, s)
  else (r, s)

/-- `StrictMath.log(x)`: the natural logarithm of fdlibm (`e_log.c`), as ported to Java's
`FdLibm.Log`. -/
def strictLog (x : Float) : Float :=
  let hx : Int := (x.toBits >>> 32).toUInt32.toInt32.toInt
  let lx := x.toBits &&& 0xFFFFFFFF
  if hx < 0x00100000 && (hx % 0x80000000 == 0 && lx == 0) then -two54 / 0.0
  else if hx < 0 then (x - x) / 0.0
  else
    let (k, x) : Int × Float := if hx < 0x00100000 then (-54, x * two54) else (0, x)
    let hx := (x.toBits >>> 32).toNat
    if hx ≥ 0x7ff00000 then x + x else
    let k := k + (hx >>> 20 : Nat) - 1023
    let hx := hx &&& 0xfffff
    let i := (hx + 0x95f64) &&& 0x100000
    let hi : UInt64 := (hx ||| (i ^^^ 0x3ff00000)).toUInt64
    let lo : UInt64 := x.toBits &&& 0xFFFFFFFF
    let x := Float.ofBits (lo ||| hi <<< 32)
    let k := k + (i >>> 20 : Nat)
    let f := x - 1.0
    let dk := Float.ofInt k
    if (2 + hx) &&& 0xfffff < 3 then
      if f == 0.0 then
        if k == 0 then 0.0 else dk * ln2hi + dk * ln2lo
      else
        let r := f * f * (0.5 - third * f)
        if k == 0 then f - r else dk * ln2hi - ((r - dk * ln2lo) - f)
    else
      let s := f / (2.0 + f)
      let z := s * s
      let w := z * z
      let t1 := w * (lg2 + w * (lg4 + w * lg6))
      let t2 := z * (lg1 + w * (lg3 + w * (lg5 + w * lg7)))
      let r := t2 + t1
      if 0x6147a ≤ hx && hx ≤ 0x6b851 then
        let hfsq := 0.5 * f * f
        if k == 0 then f - (hfsq - s * (hfsq + r))
        else dk * ln2hi - ((hfsq - (s * (hfsq + r) + dk * ln2lo)) - f)
      else
        if k == 0 then f - s * (f - r) else dk * ln2hi - ((s * (f - r) - dk * ln2lo) - f)
where
  two54 : Float := .ofBits 0x4350000000000000
  ln2hi : Float := .ofBits 0x3fe62e42fee00000
  ln2lo : Float := .ofBits 0x3dea39ef35793c76
  third : Float := .ofBits 0x3fd5555555555555
  lg1 : Float := .ofBits 0x3fe5555555555593
  lg2 : Float := .ofBits 0x3fd999999997fa04
  lg3 : Float := .ofBits 0x3fd2492494229359
  lg4 : Float := .ofBits 0x3fcc71c51d8e78af
  lg5 : Float := .ofBits 0x3fc7466496cb03de
  lg6 : Float := .ofBits 0x3fc39a09d078c69f
  lg7 : Float := .ofBits 0x3fc2f112df3e5244

/-- `nextGaussian()`: a standard normal deviate by Marsaglia's polar method; each accepted pair of
uniform deviates gives two normal deviates, and the second one is kept for the next call. -/
def nextGaussian (s : Random) : Float × Random :=
  match s.nextNextGaussian with
  | some z => (z, { s with nextNextGaussian := none })
  | none =>
    let ((x, y), s) := Normal.polar nextDouble strictLog false s
    (x, { s with nextNextGaussian := some y })

/-- `nextBytes(bytes)` for an array of `n` bytes: the bytes of `nextInt()`, least significant first,
four at a time. -/
def nextBytes (s : Random) (n : Nat) : ByteArray × Random :=
  loop s n (.emptyWithCapacity n)
where
  /-- Fill `n` more bytes. -/
  loop (s : Random) (n : Nat) (b : ByteArray) : ByteArray × Random :=
    if n = 0 then (b, s) else
    let (x, s) := s.nextInt
    let x := x.toUInt32
    let k := min n 4
    let b := (List.range k).foldl (fun b i => b.push (x >>> (8 * i).toUInt32).toUInt8) b
    loop s (n - k) b
  termination_by n
  decreasing_by lia

/-- `Collections.shuffle(list, rnd)`: for `i` from `list.size` down to `2`, swap the element at
`i - 1` with the one at `nextInt(i)`. -/
def shuffle (s : Random) (list : Array α) : Array α × Random :=
  Shuffle.fisherYates (fun n s => let (j, s) := s.nextIntBelow n.toInt32; (j.toNatClampNeg, s))
    list s

end Random

end Random.Java
