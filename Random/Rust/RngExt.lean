/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Rust.Rng
public import Std.Data.HashSet

public section

/-! # Rust's `RngExt` methods and slice sampling

The methods of Rust's `rand::RngExt` and of the slice traits of `rand::seq`, on any generator of
`Random.Rust.Rng`: from the same generator, `random*`, `randomRange`, `randomBool`, `randomRatio`,
`fill`, `shuffle`, `partialShuffle`, `choose`, `sample`, `indexSample`, `weightedIndex` and
`chooseWeighted` give the same values as `rand`, one value at a time.

Rust picks an algorithm by the type of the values, which Lean doesn't have here, so the functions
on integers take the width `bits` of the Rust type: `8`, `16`, `32`, `64` or `128`. An integer type
is signed when its lower bound is negative. `usize` is the 64-bit `usize` of 64-bit platforms, which
`rand` samples as a `u32` when the bound fits in 32 bits.

This follows `rand` 0.10.

Sample usage:
```
import Random.Rust.RngExt
import Random.Rust.Xoshiro

open Random.Rust

#eval (Rng.randomRange (SmallRng.seedFromU64 42) 1 7 (bits := 32)).1 -- 5
```
-/

namespace Random.Rust.Rng
variable [Rng σ]

/-- `random::<u128>()`: two 64-bit words, low word first. -/
def randomU128 (s : σ) : Nat × σ :=
  let (x, s) := nextU64 s
  let (y, s) := nextU64 s
  (y.toNat * 2 ^ 64 + x.toNat, s)

/-- A word of `w` bits, for `w` = `32`, `64` or `128`, as `random::<u32>()`, `random::<u64>()` and
`random::<u128>()`. -/
def randomWord (w : Nat) (s : σ) : Nat × σ :=
  if w ≤ 32 then let (x, s) := nextU32 s; (x.toNat, s)
  else if w ≤ 64 then let (x, s) := nextU64 s; (x.toNat, s)
  else randomU128 s

/-- The width of the words that `rand` draws for an integer type of `bits` bits: at least `32`. -/
@[inline] def sampleWidth (bits : Nat) : Nat := max 32 bits

/-- `random()` for an integer type of `bits` bits, signed if `signed`: a word of the sample width,
truncated and read as two's complement if signed. -/
def randomInt (s : σ) (bits : Nat := 64) (signed : Bool := false) : Int × σ :=
  let (x, s) := randomWord (sampleWidth bits) s
  let x := x % 2 ^ bits
  (if signed && x ≥ 2 ^ (bits - 1) then (x : Int) - 2 ^ bits else x, s)

/-- `random::<bool>()`: whether the 32-bit word has its high bit set. -/
def randomBoolean (s : σ) : Bool × σ :=
  let (x, s) := nextU32 s
  (x ≥ 0x80000000, s)

/-- `random::<f64>()`: the high 53 bits of a 64-bit word over `2 ^ 53`. -/
def randomF64 (s : σ) : Float × σ :=
  let (x, s) := nextU64 s
  ((x >>> 11).toFloat * (1.0 / 9007199254740992.0), s)

/-- `random::<f32>()`: the high 24 bits of a 32-bit word over `2 ^ 24`. -/
def randomF32 (s : σ) : Float32 × σ :=
  let (x, s) := nextU32 s
  ((x >>> 8).toFloat32 * (1.0 / 16777216.0), s)

/-- `sample(Open01)` for `f64`: a double in `(0, 1)`, an odd multiple of `2 ^ -53`. -/
def randomOpen01 (s : σ) : Float × σ :=
  let (x, s) := nextU64 s
  (Float.ofBits ((0x3ff0000000000000 : UInt64) ||| x >>> 12) - (1.0 - 1.1102230246251565e-16), s)

/-- `sample(OpenClosed01)` for `f64`: a double in `(0, 1]`. -/
def randomOpenClosed01 (s : σ) : Float × σ :=
  let (x, s) := nextU64 s
  ((x >>> 11 + 1).toFloat * (1.0 / 9007199254740992.0), s)

/-- `sample_single_inclusive`: a number below `range`, for `0 < range < 2 ^ w`, by Canon's method
with words of `w` bits: the high part of the product with one word, corrected by the carry of the
product with a second word when the low part of the first is large. -/
def canon (s : σ) (w range : Nat) : Nat × σ :=
  let (x, s) := randomWord w s
  let p := x * range
  let lo := p % 2 ^ w
  if lo > 2 ^ w - range then
    let (y, s) := randomWord w s
    let carry := if lo + y * range / 2 ^ w ≥ 2 ^ w then 1 else 0
    (p / 2 ^ w + carry, s)
  else (p / 2 ^ w, s)

/-- `UniformInt::sample`: a number below `range`, for `0 < range < 2 ^ w`, by Lemire's method with
words of `w` bits and the threshold `(2 ^ w - range) % range`. -/
def lemire (s : σ) (w range : Nat) : Nat × σ :=
  loop ((2 ^ w - range) % range) s
where
  /-- Draw until the low part is at least the threshold `t`. -/
  loop (t : Nat) (s : σ) : Nat × σ :=
    let (x, s) := randomWord w s
    if x * range % 2 ^ w ≥ t then (x * range / 2 ^ w, s) else loop t s
  partial_fixpoint

/-- `random_range(low..high)`, or `random_range(low..=high)` if `inclusive`, for an integer type of
`bits` bits, by Canon's method. It is `low` without drawing for an empty range, where Rust
panics. -/
def randomRange (s : σ) (low high : Int) (bits : Nat := 64) (inclusive : Bool := false) :
    Int × σ :=
  let high := if inclusive then high else high - 1
  if high < low then (low, s) else
  let range := (high - low + 1).toNat
  if range = 2 ^ bits then randomInt s bits (low < 0)
  else let (x, s) := canon s (sampleWidth bits) range; (low + x, s)

/-- `random_range(low..high)`, or `random_range(low..=high)` if `inclusive`, for `usize` on 64-bit
platforms: with 32-bit words when `high` fits in 32 bits, else with 64-bit words. -/
def randomRangeUsize (s : σ) (low high : Nat) (inclusive : Bool := false) : Nat × σ :=
  let (x, s) := randomRange s low high (if high < 2 ^ 32 then 32 else 64) inclusive
  (x.toNat, s)

/-- `random_range(low..high)` and `random_range(low..=high)` for `f64`: `low + (high - low) * u`,
where `u` is a multiple of `2 ^ -52` in `[0, 1)`. -/
def randomRangeF64 (s : σ) (low high : Float) : Float × σ :=
  let (x, s) := nextU64 s
  ((Float.ofBits ((0x3ff0000000000000 : UInt64) ||| x >>> 12) - 1.0) * (high - low) + low, s)

/-- `random_range(low..high)` and `random_range(low..=high)` for `f32`: `low + (high - low) * u`,
where `u` is a multiple of `2 ^ -23` in `[0, 1)`. -/
def randomRangeF32 (s : σ) (low high : Float32) : Float32 × σ :=
  let (x, s) := nextU32 s
  ((Float32.ofBits ((0x3f800000 : UInt32) ||| x >>> 9) - 1.0) * (high - low) + low, s)

/-- `random_bool(p)`: whether a 64-bit word is below `p * 2 ^ 64`; `true` without drawing if
`p = 1`. -/
def randomBool (s : σ) (p : Float) : Bool × σ :=
  if p == 1.0 then (true, s) else
  let (x, s) := nextU64 s
  (x < (p * 18446744073709551616.0).toUInt64, s)

/-- `random_ratio(numerator, denominator)`: `random_bool` of the ratio as a double; `true` without
drawing if they are equal. -/
def randomRatio (s : σ) (numerator denominator : UInt32) : Bool × σ :=
  if numerator == denominator then (true, s) else
  let (x, s) := nextU64 s
  (x < (numerator.toFloat / denominator.toFloat * 18446744073709551616.0).toUInt64, s)

/-- `fill(&mut [u8])`: `n` bytes from `fill_bytes`. -/
def fill (s : σ) (n : Nat) : ByteArray × σ := fillBytes s n

/-- `calculate_bound_u32(m)`: the largest product `m * (m + 1) * ⋯` below `2 ^ 32`, and the number
of its factors. -/
def boundU32 (m : Nat) : Nat × Nat :=
  loop m (m + 1) 1
where
  /-- Multiply by `c` while the product fits. -/
  loop (p c k : Nat) : Nat × Nat :=
    if p * c < 2 ^ 32 then loop (p * c) (c + 1) (k + 1) else (p, k)
  partial_fixpoint

/-- `IncreasingUniform`: the state of the index chooser of `partial_shuffle`, which gives an index
at most `n` for `n = n₀, n₀ + 1, …`, several at a time from one 32-bit draw `chunk`. -/
structure IncreasingUniform where
  /-- The bound of the last index. -/
  n : Nat
  /-- The packed indices not used yet. -/
  chunk : Nat := 0
  /-- The number of indices left in `chunk`. -/
  remaining : Nat := 0

/-- `IncreasingUniform::next_index`: an index at most `n + 1`. -/
def IncreasingUniform.next (c : IncreasingUniform) (s : σ) : Nat × IncreasingUniform × σ :=
  let n := c.n + 1
  let (chunk, remaining, s) :=
    if c.remaining = 0 then
      let (bound, k) := boundU32 n
      let (x, s) := canon s 32 bound
      (x, k - 1, s)
    else (c.chunk, c.remaining - 1, s)
  if remaining = 0 then (chunk, ⟨n, chunk, 0⟩, s)
  else (chunk % n, ⟨n, chunk / n, remaining⟩, s)

/-- `partial_shuffle(amount)`: for `i` from `a.size - amount` up to `a.size - 1`, swap the element
at `i` with one at an index at most `i`; the last `amount` elements are the sample. -/
def partialShuffle (s : σ) (a : Array α) (amount : Nat) : Array α × σ :=
  let n := a.size - amount
  if a.size < 2 ^ 32 - 1 then
    loop32 a n ⟨n, 0, if n = 0 then 1 else 0⟩ s amount
  else loop64 a n s amount
where
  /-- Swap at `i` and the next `k - 1` positions, with `IncreasingUniform`. -/
  loop32 (a : Array α) (i : Nat) (c : IncreasingUniform) (s : σ) : Nat → Array α × σ
    | 0 => (a, s)
    | k+1 =>
      let (j, c, s) := c.next s
      loop32 (a.swapIfInBounds i j) (i + 1) c s k
  /-- Swap at `i` and the next `k - 1` positions, with `random_range(..i + 1)`. -/
  loop64 (a : Array α) (i : Nat) (s : σ) : Nat → Array α × σ
    | 0 => (a, s)
    | k+1 =>
      let (j, s) := randomRangeUsize s 0 (i + 1)
      loop64 (a.swapIfInBounds i j) (i + 1) s k

/-- `shuffle()`: `partial_shuffle(len)`, without drawing for at most one element. -/
def shuffle (s : σ) (a : Array α) : Array α × σ :=
  if a.size ≤ 1 then (a, s) else partialShuffle s a a.size

/-- `choose()`: an element at `random_range(..len)`, or `none` without drawing if `a` is empty. -/
def choose (s : σ) (a : Array α) : Option α × σ :=
  if a.isEmpty then (none, s) else
  let (i, s) := randomRangeUsize s 0 a.size
  (a[i]?, s)

/-- `index::sample(length, amount)`: `amount` distinct indices below `length`, by Floyd's
algorithm, a partial Fisher-Yates shuffle or rejection sampling, as `rand` chooses from the sizes.
It is `range amount` without drawing when `amount > length`, where Rust panics. -/
def indexSample (s : σ) (length amount : Nat) : Array Nat × σ :=
  if amount > length then (Array.range amount, s)
  else if length ≥ 2 ^ 32 then rejection s 64 length amount
  else
    let big := length ≥ 500000
    let a := amount.toFloat32
    let l := length.toFloat32
    if amount < 163 then
      let m4 := (if big then 8.0 / 45.0 else 1.6) * a
      if amount > 11 && l < ((if big then 70.0 / 9.0 else 10.0) + m4) * a then
        inplace s length amount
      else floyd s length amount
    else if l < (if big then 330.0 / 9.0 else 270.0) * a then inplace s length amount
    else rejection s 32 length amount
where
  /-- `sample_floyd`. -/
  floyd (s : σ) (length amount : Nat) : Array Nat × σ :=
    (List.range amount).foldl (init := (Array.emptyWithCapacity amount, s)) fun (r, s) k =>
      let j := length - amount + k
      let (t, s) := canon s 32 (j + 1)
      let r := match r.idxOf? t with
        | some p => r.set! p j
        | none => r
      (r.push t, s)
  /-- `sample_inplace`. -/
  inplace (s : σ) (length amount : Nat) : Array Nat × σ :=
    let (r, s) := (List.range amount).foldl (init := (Array.range length, s)) fun (r, s) i =>
      let (j, s) := canon s 32 (length - i)
      (r.swapIfInBounds i (i + j), s)
    (r.extract 0 amount, s)
  /-- `sample_rejection`, with `Uniform::new(0, length)` on words of `w` bits. -/
  rejection (s : σ) (w length amount : Nat) : Array Nat × σ :=
    loop w length {} (Array.emptyWithCapacity amount) s amount
  /-- Draw `k` more distinct indices. -/
  loop (w length : Nat) (seen : Std.HashSet Nat) (r : Array Nat) (s : σ) :
      Nat → Array Nat × σ
    | 0 => (r, s)
    | k+1 =>
      let (x, s) := draw w length seen s
      loop w length (seen.insert x) (r.push x) s k
  /-- Draw until the index is new. -/
  draw (w length : Nat) (seen : Std.HashSet Nat) (s : σ) : Nat × σ :=
    let (x, s) := lemire s w length
    if x ∈ seen then draw w length seen s else (x, s)
  partial_fixpoint

/-- `sample(amount)` of a slice: the elements at the indices of `indexSample`, in that order, for
`min amount a.size` elements. -/
def sample [Inhabited α] (s : σ) (a : Array α) (amount : Nat) : Array α × σ :=
  let (idx, s) := indexSample s a.size (min amount a.size)
  (idx.map (a[·]!), s)

/-- `WeightedIndex::new(weights).sample()` for `f64` weights: the number of running sums of
`weights`, the total excluded, at most a draw of `Uniform::new(0, total)`. It is `0` without
drawing if `weights` is empty. -/
def weightedIndex (s : σ) (weights : Array Float) : Nat × σ :=
  if weights.isEmpty then (0, s) else
  let (cum, total) := (weights.extract 1).foldl (init := (#[], weights[0]!)) fun (c, t) w =>
    (c.push t, t + w)
  let scale := scaleLoop total total
  let (x, s) := nextU64 s
  let u := (Float.ofBits ((0x3ff0000000000000 : UInt64) ||| x >>> 12) - 1.0) * scale + 0.0
  (cum.foldl (fun k c => if c ≤ u then k + 1 else k) 0, s)
where
  /-- `new_bounded`: decrease `scale` until `scale * (1 - ε) ≤ high`. -/
  scaleLoop (high scale : Float) : Float :=
    if scale * (1.0 - 2.220446049250313e-16) + 0.0 ≤ high || scale ≤ 0.0 then scale
    else scaleLoop high (Float.ofBits (scale.toBits - 1))
  partial_fixpoint

/-- `WeightedIndex::new(weights).sample()` for integer weights of an unsigned type of `bits`
bits: the number of running sums of `weights`, the total excluded, at most a draw of
`Uniform::new(0, total)` by Lemire's method. It is `0` without drawing if the total is `0`. -/
def weightedIndexNat (s : σ) (weights : Array Nat) (bits : Nat := 32) : Nat × σ :=
  if weights.isEmpty then (0, s) else
  let (cum, total) := (weights.extract 1).foldl (init := (#[], weights[0]!)) fun (c, t) w =>
    (c.push t, t + w)
  if total = 0 then (0, s) else
  let (x, s) := lemire s (sampleWidth bits) total
  (cum.foldl (fun k c => if c ≤ x then k + 1 else k) 0, s)

/-- `choose_weighted(weight)` with `f64` weights: the element at `weightedIndex`. It is `none`
without drawing if `a` is empty. -/
def chooseWeighted (s : σ) (a : Array α) (weight : α → Float) : Option α × σ :=
  if a.isEmpty then (none, s) else
  let (i, s) := weightedIndex s (a.map weight)
  (a[i]?, s)

end Random.Rust.Rng
