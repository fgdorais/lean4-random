/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Compat.Julia.Xoshiro
public import Random.Distribution.Ziggurat.Julia
public import Random.Sample.Shuffle
public import Random.Uniform.Float
public import Random.Uniform.Int

public section

/-! # Julia's `rand`, `randn` and friends

The functions of Julia's `Random` on its default generator `Xoshiro`: from the same seed,
`randU64`, `randBits`, `randU128`, `randBool`, `randF64`, `randF32`, `randRange`, `randElem`,
`randn`, `randexp`, `shuffle`, `randperm` and `randcycle` give the same values as Julia, one value
at a time, and `randArrayF64`, `randArrayF32` and `randBytes` give the arrays of `rand(rng, n)`,
`rand(rng, Float32, n)` and `rand(rng, UInt8, n)`.

Arrays need care: for 64 bytes or more, Julia fills arrays of floats and integers with eight
generators seeded from the main one, interleaved, and then the main generator fills the rest, so
`rand(rng, n)` doesn't give the values of `n` calls of `rand(rng)`. The other arrays, such as
`rand(rng, 1:6, n)` or `randn(rng, n)`, are filled one value at a time.

Integer types are given by their width `bits`; an integer type is signed when its lower bound is
negative. Indices are one-based, as in Julia.

Integers in ranges use Lemire's method and masked rejection, `randn` and `randexp` the integer
ziggurat method of `Random.Distribution.Ziggurat` with Julia's tables, and `shuffle`, `randperm`
and `randcycle` the shuffles of `Random.Sample.Shuffle`.

`randn` and `randexp` use `exp` and `log1p` in their rare slow cases. Julia has its own versions of
these, whose results can differ from those of the C library, used here, by an ulp: in a test of
2,000,000 deviates, one deviate from the normal tail differed by an ulp.

This follows `stdlib/Random/src` of Julia 1.11 and later.

Sample usage:
```
import Random.Compat.Julia.Random

open Random.Julia

#eval ((Xoshiro.new 42).randRange 1 6).1 -- 4, as `rand(Xoshiro(42), 1:6)`
```
-/

namespace Random.Julia.Xoshiro

/-- `rand(rng, UInt32)`, `rand(rng, UInt16)` and the like for `bits` up to `64`: the high `bits`
bits of a 64-bit word. -/
def randBits (x : Xoshiro) (bits : Nat) : Nat × Xoshiro :=
  let (r, x) := x.next
  ((r >>> (64 - bits).toUInt64).toNat, x)

/-- `rand(rng, UInt64)`. -/
def randU64 (x : Xoshiro) : UInt64 × Xoshiro := x.next

/-- `rand(rng, UInt128)`: two 64-bit words, high word first. -/
def randU128 (x : Xoshiro) : Nat × Xoshiro :=
  let (a, x) := x.next
  let (b, x) := x.next
  (a.toNat * 2 ^ 64 + b.toNat, x)

/-- `rand(rng, Bool)`: the bit 56 of a 64-bit word. -/
def randBool (x : Xoshiro) : Bool × Xoshiro :=
  let (r, x) := x.next
  (r >>> 56 &&& 1 = 1, x)

/-- `rand(rng)` and `rand(rng, Float64)`: the high 53 bits of a 64-bit word over `2 ^ 53`. -/
def randF64 (x : Xoshiro) : Float × Xoshiro :=
  let (r, x) := x.next
  (Uniform.float53 r, x)

/-- `rand(rng, Float32)`: the high 24 bits of a 64-bit word over `2 ^ 24`. -/
def randF32 (x : Xoshiro) : Float32 × Xoshiro :=
  let (r, x) := x.next
  ((r >>> 40).toFloat32 * (1.0 / 16777216.0), x)

/-- The two's complement value of `n` modulo `2 ^ bits` if `signed`, else `n` modulo `2 ^ bits`. -/
private def wrap (n : Int) (bits : Nat) (signed : Bool) : Int :=
  let m := (n % 2 ^ bits).toNat
  if signed && m ≥ 2 ^ (bits - 1) then (m : Int) - 2 ^ bits else m

/-- `SamplerRangeNDL`: a number below `s`, for `0 < s < 2 ^ w` with `w` = `32` or `64`, by
Lemire's nearly divisionless method, with the threshold computed only when needed. -/
def ndl (x : Xoshiro) (w s : Nat) : Nat × Xoshiro := Uniform.lemire (randBits · w) w s x

/-- Masked rejection: a number at most `m`, from words of `next` masked to the bit length of `m`. -/
def lessThanMasked (next : Xoshiro → Nat × Xoshiro) (m : Nat) (x : Xoshiro) : Nat × Xoshiro :=
  Uniform.rejection (fun k x => let (r, x) := next x; (r % 2 ^ k, x)) (m.log2 + 1) (m + 1) x

/-- `rand(rng, a:b)` for an integer type of `bits` bits: Lemire's nearly divisionless method with
words of `32` bits for types up to 32 bits and `64` bits for 64-bit types, and masked rejection for
128-bit types. It is `a` without drawing for an empty range, where Julia throws. -/
def randRange (x : Xoshiro) (a b : Int) (bits : Nat := 64) : Int × Xoshiro :=
  if b < a then (a, x)
  else if bits ≤ 64 then
    let w := if bits ≤ 32 then 32 else 64
    let s := (b - a + 1).toNat % 2 ^ w
    if s = 0 then
      let (r, x) := x.randBits w
      (wrap (a + r) bits (a < 0), x)
    else let (r, x) := ndl x w s; (a + r, x)
  else
    let m := (b - a).toNat
    let (r, x) := if m < 2 ^ 64 then
        lessThanMasked (fun x => let (r, x) := x.next; (r.toNat, x)) m x
      else lessThanMasked randU128 m x
    (a + r, x)

/-- `rand(rng, A)`: an element of `A` at `rand(rng, 1:length(A))`; `none` without drawing if `A`
is empty. -/
def randElem (x : Xoshiro) (a : Array α) : Option α × Xoshiro :=
  if a.isEmpty then (none, x) else
  let (i, x) := x.randRange 1 a.size
  (a[i.toNat - 1]?, x)

/-- `xoshiro_bulk`: the `len` bytes that Julia writes into an array of floats or integers, where
`f` maps each 64-bit word to the 8 bytes written. From 64 bytes, eight generators are seeded from
`x` and fill blocks of 64 bytes, one word each, then `x` fills the rest, the last word truncated. -/
def bulk (x : Xoshiro) (len : Nat) (f : UInt64 → UInt64) : ByteArray × Xoshiro := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  let mut x := x
  if len ≥ 64 then
    let mut lanes : Array (Array UInt64) := #[]
    for c in [0x02011ce34bce797f, 0x5a94851fb48a6e05, 0x3688cf5d48899fa7, 0x867b4bb4c42e5661] do
      let mut l := #[]
      for _ in [0:8] do
        let (r, x') := x.next; x := x'
        l := l.push (c * r)
      lanes := lanes.push l
    let mut gs : Array Xoshiro :=
      (Array.range 8).map fun i => .ofState lanes[0]![i]! lanes[1]![i]! lanes[2]![i]! lanes[3]![i]!
    for _ in [0:len / 64] do
      for i in [0:8] do
        let (r, g) := gs[i]!.next
        gs := gs.set! i g
        out := pushLE out (f r) 8
  while out.size < len do
    let (r, x') := x.next; x := x'
    out := pushLE out (f r) (min 8 (len - out.size))
  return (out, x)
where
  /-- Push the `k` low bytes of `w`, least significant first. -/
  pushLE (b : ByteArray) (w : UInt64) (k : Nat) : ByteArray :=
    (List.range k).foldl (fun b i => b.push (w >>> (8 * i).toUInt64).toUInt8) b

/-- `rand(rng, UInt8, n)`, and the bytes of `rand(rng, T, k)` for the other integer types `T`. -/
def randBytes (x : Xoshiro) (n : Nat) : ByteArray × Xoshiro := bulk x n id

/-- `rand(rng, n)`: `n` doubles in `[0, 1)`, filled as `xoshiro_bulk` does. -/
def randArrayF64 (x : Xoshiro) (n : Nat) : Array Float × Xoshiro :=
  let (b, x) := bulk x (8 * n) fun r => (Uniform.float53 r).toBits
  ((Array.range n).map fun i => Float.ofBits <|
    (List.range 8).foldr (fun j w => w <<< 8 ||| b[8 * i + j]!.toUInt64) 0, x)

/-- `rand(rng, Float32, n)`: `n` floats in `[0, 1)`, filled as `xoshiro_bulk` does, each 64-bit
word giving two floats, from its low half first. -/
def randArrayF32 (x : Xoshiro) (n : Nat) : Array Float32 × Xoshiro :=
  let g (u : UInt32) : UInt32 := ((u >>> 8).toFloat32 * (1.0 / 16777216.0)).toBits
  let (b, x) := bulk x (4 * n) fun r =>
    (g (r >>> 32).toUInt32).toUInt64 <<< 32 ||| (g r.toUInt32).toUInt64
  ((Array.range n).map fun i => Float32.ofBits <|
    (List.range 4).foldr (fun j w => w <<< 8 ||| b[4 * i + j]!.toUInt32) 0, x)

/-- The words of the ziggurat methods: `r` first if given, then the 52 high bits of `next`. -/
@[inline] private def zigWord : Xoshiro × Option UInt64 → UInt64 × (Xoshiro × Option UInt64)
  | (x, some r) => (r, (x, none))
  | (x, none) => let (r, x) := x.next; (r >>> 12, (x, none))

/-- The doubles of `rand(rng)` for the ziggurat methods. -/
@[inline] private def zigUnif (s : Xoshiro × Option UInt64) : Float × (Xoshiro × Option UInt64) :=
  let (u, x) := s.1.randF64; (u, (x, s.2))

/-- `_randn(rng, r)`: a standard normal deviate by Julia's ziggurat method from the 52 low bits of
`r`, drawing more only in the rare slow cases: bit `0` gives the sign, and the next 51 bits the
integer, whose low 8 bits give the layer. -/
def randnOf (x : Xoshiro) (r : UInt64) : Float × Xoshiro :=
  let (v, (x, _)) := Ziggurat.intNormal Ziggurat.juliaNormal zigWord zigUnif
    (fun r => let r := r &&& 0x000fffffffffffff; ((r >>> 1 &&& 0xff).toNat, r &&& 1 = 1, r >>> 1))
    (x, some r)
  (v, x)

/-- `randn(rng)`: a standard normal deviate by Julia's ziggurat method. -/
def randn (x : Xoshiro) : Float × Xoshiro :=
  let (r, x) := x.next
  randnOf x (r >>> 12)

/-- `_randexp(rng, r)`: a standard exponential deviate by Julia's ziggurat method from the 52 low
bits of `r`, drawing more only in the rare slow cases: the low 8 bits give the layer. -/
def randexpOf (x : Xoshiro) (r : UInt64) : Float × Xoshiro :=
  let (v, (x, _)) := Ziggurat.intExponential Ziggurat.juliaExponential zigWord zigUnif
    (fun r => let r := r &&& 0x000fffffffffffff; ((r &&& 0xff).toNat, r)) (x, some r)
  (v, x)

/-- `randexp(rng)`: a standard exponential deviate by Julia's ziggurat method. -/
def randexp (x : Xoshiro) : Float × Xoshiro :=
  let (r, x) := x.next
  randexpOf x (r >>> 12)

/-- The arrays of `randn!` and `randexp!` on `Array{Float64}`: below 7 elements, `n` calls of
`f`; from 7 elements, the words of `rand!(rng, Vector{UInt64}(undef, n))`, as `bulk` fills them,
each turned into a deviate by `fOf` after the whole array is filled. -/
def randArrayWith (f : Xoshiro → Float × Xoshiro) (fOf : Xoshiro → UInt64 → Float × Xoshiro)
    (x : Xoshiro) (n : Nat) : Array Float × Xoshiro := Id.run do
  let mut out := Array.emptyWithCapacity n
  let mut x := x
  if n < 7 then
    for _ in [0:n] do
      let (v, x') := f x; x := x'
      out := out.push v
  else
    let (b, x') := bulk x (8 * n) id; x := x'
    for i in [0:n] do
      let w : UInt64 := (List.range 8).foldr (fun j w => w <<< 8 ||| b[8 * i + j]!.toUInt64) 0
      let (v, x') := fOf x (w >>> 12); x := x'
      out := out.push v
  return (out, x)

/-- `randn(rng, n)`: `n` standard normal deviates, as `randn!` fills an `Array{Float64}`. -/
def randnArray (x : Xoshiro) (n : Nat) : Array Float × Xoshiro := randArrayWith randn randnOf x n

/-- `randexp(rng, n)`: `n` standard exponential deviates, as `randexp!` fills an
`Array{Float64}`. -/
def randexpArray (x : Xoshiro) (n : Nat) : Array Float × Xoshiro :=
  randArrayWith randexp randexpOf x n

/-- `rand(rng, 1:n) - 1`: a number below `n`, for the shuffles. -/
private def below (n : Nat) (x : Xoshiro) : Nat × Xoshiro :=
  let (j, x) := x.randRange 1 n
  (j.toNat - 1, x)

/-- `shuffle!(rng, a)`: for `i` from `2` to `length(a)`, swap the elements at `i` and at
`rand(rng, 1:i)`, one-based. -/
def shuffle (x : Xoshiro) (a : Array α) : Array α × Xoshiro := Shuffle.fisherYatesUp below a x

/-- `randperm(rng, n)`: a random permutation of `1, …, n`, by the inside-out shuffle. -/
def randperm (x : Xoshiro) (n : Nat) : Array Nat × Xoshiro :=
  let (a, x) := Shuffle.insideOut below n x
  (a.map (· + 1), x)

/-- `randcycle(rng, n)`: a random cyclic permutation of `1, …, n`, by Sattolo's algorithm. -/
def randcycle (x : Xoshiro) (n : Nat) : Array Nat × Xoshiro :=
  let (a, x) := Shuffle.sattolo below n x
  (a.map (· + 1), x)

end Random.Julia.Xoshiro
