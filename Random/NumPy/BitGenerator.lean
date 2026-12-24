/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.NumPy.SeedSequence
public import Random.MersenneTwister.InitByArray
public import Random.Philox.Philox4

public section

/-! # NumPy's bit generators

The bit generators of `numpy.random`, seeded as NumPy seeds them, through `SeedSequence`:

- `PCG64`, the default bit generator of `numpy.random.default_rng`: a 128-bit linear congruential
  generator with the XSL-RR output function, by O'Neill.
- `PCG64DXSM`, its variant with a cheaper multiplier and the DXSM output function.
- `SFC64`, Chris Doty-Humphrey's small fast chaotic generator.
- `MT19937`, the Mersenne Twister, seeded from `SeedSequence`, or with NumPy's legacy seeding.
- `Philox`, the counter-based Philox4x64-10.

The class `BitGenerator` gives the three ways in which NumPy's `Generator` reads them: 64-bit words,
32-bit words and doubles in `[0, 1)`. As in NumPy, the 64-bit generators make 32-bit words from the
low and then the high half of a 64-bit word, and their doubles are the high 53 bits of a 64-bit
word times `2⁻⁵³`; `MT19937` makes 64-bit words from two 32-bit words, the first one high, and its
doubles from two 32-bit words, as Python's `random.random()`.

This follows `numpy/random` of NumPy 2: `_pcg64.pyx`, `_sfc64.pyx`, `_mt19937.pyx`, `_philox.pyx`
and their C sources.
-/

namespace Random.NumPy

/-- A NumPy bit generator with states `σ`. -/
class BitGenerator (σ : Type) where
  /-- `next_uint64`. -/
  next64 : σ → UInt64 × σ
  /-- `next_uint32`. -/
  next32 : σ → UInt32 × σ
  /-- `next_double`: a double in `[0, 1)`. -/
  nextDouble : σ → Float × σ

/-- `uint64_to_double`: the high 53 bits of `x` times `2⁻⁵³`. -/
@[inline] def uint64ToDouble (x : UInt64) : Float :=
  (x >>> 11).toFloat * (1.0 / 9007199254740992.0)

/-- Unsigned 128-bit words, as a high and a low 64-bit word. -/
structure U128 where
  /-- The high 64 bits. -/
  hi : UInt64
  /-- The low 64 bits. -/
  lo : UInt64
deriving Inhabited, BEq, Repr

namespace U128

/-- The word `n % 2 ^ 128`. -/
def ofNat (n : Nat) : U128 := ⟨(n / 2 ^ 64).toUInt64, n.toUInt64⟩

/-- The value of the word. -/
def toNat (x : U128) : Nat := x.hi.toNat * 2 ^ 64 + x.lo.toNat

/-- Sum modulo `2 ^ 128`. -/
@[inline] protected def add (x y : U128) : U128 :=
  let lo := x.lo + y.lo
  ⟨x.hi + y.hi + (if lo < y.lo then 1 else 0), lo⟩

/-- Product modulo `2 ^ 128`. -/
@[inline] protected def mul (x y : U128) : U128 :=
  ⟨UInt64.mulHi x.lo y.lo + x.hi * y.lo + x.lo * y.hi, x.lo * y.lo⟩

/-- Product with a 64-bit word modulo `2 ^ 128`. -/
@[inline] def mul64 (x : U128) (y : UInt64) : U128 :=
  ⟨UInt64.mulHi x.lo y + x.hi * y, x.lo * y⟩

end U128

/-- `rotr`: rotate a 64-bit word right. -/
@[inline] private def rotr (x : UInt64) (r : UInt64) : UInt64 :=
  x >>> r ||| x <<< ((0 - r) &&& 63)

/-- The jump of `jumped()`: `(φ - 1) 2¹²⁸` for the golden ratio `φ`. -/
def pcgJump : Nat := 0x9e3779b97f4a7c15f39cc0605cedc835

/-- `pcg_advance_lcg_128`: `delta` steps of `x ↦ mult x + plus` modulo `2 ^ 128`, in `O(log delta)`
steps. -/
def advanceLCG128 (state mult plus delta : Nat) : Nat :=
  loop mult plus 1 0 delta
where
  /-- Square-and-multiply on the remaining `delta`. -/
  loop (mult plus accMult accPlus : Nat) (delta : Nat) : Nat :=
    if delta = 0 then (accMult * state + accPlus) % 2 ^ 128 else
    let (accMult, accPlus) := if delta % 2 = 1 then
      (accMult * mult % 2 ^ 128, (accPlus * mult + plus) % 2 ^ 128) else (accMult, accPlus)
    loop (mult * mult % 2 ^ 128) ((mult + 1) * plus % 2 ^ 128) accMult accPlus (delta / 2)
  termination_by delta
  decreasing_by lia

/-- NumPy's `PCG64`: a 128-bit state, a 128-bit odd increment and a buffered 32-bit word. -/
structure PCG64 where
  /-- The state. -/
  state : U128
  /-- The increment, odd. -/
  inc : U128
  /-- The high half of the last 64-bit word, if `next32` hasn't used it yet. -/
  buffer : Option UInt32 := none

namespace PCG64

/-- The multiplier `0x2360ed051fc65da44385df649fccf645`. -/
@[inline] def mult : U128 := ⟨2549297995355413924, 4865540595714422341⟩

/-- One step of the generator. -/
@[inline] def step (s : PCG64) : PCG64 := { s with state := (s.state.mul mult).add s.inc }

/-- `pcg64_set_seed`: the state and increment from the seed words `initstate` and `initseq`. -/
def ofSeed (initstate initseq : U128) : PCG64 :=
  let inc := U128.ofNat (initseq.toNat * 2 + 1)
  let s : PCG64 := step ⟨⟨0, 0⟩, inc, none⟩
  step { s with state := s.state.add initstate }

/-- `PCG64(seed)`: seeded from the four 64-bit words of `seed.generateState64 4`. -/
def ofSeedSequence (seed : SeedSequence) : PCG64 :=
  let v := seed.generateState64 4
  ofSeed ⟨v[0]!, v[1]!⟩ ⟨v[2]!, v[3]!⟩

/-- `PCG64(n)`, the bit generator of `numpy.random.default_rng(n)`. -/
def new (n : Nat) : PCG64 := ofSeedSequence (.ofNat n)

/-- `next_uint64`: step, then the XSL-RR output of the new state. -/
@[inline] def next64 (s : PCG64) : UInt64 × PCG64 :=
  let s := s.step
  (rotr (s.state.hi ^^^ s.state.lo) (s.state.hi >>> 58), s)

/-- `advance(delta)`: as `delta` steps, in `O(log delta)` steps; clears the buffered word. -/
def advance (s : PCG64) (delta : Nat) : PCG64 :=
  ⟨.ofNat (advanceLCG128 s.state.toNat mult.toNat s.inc.toNat (delta % 2 ^ 128)), s.inc, none⟩

/-- `jumped(jumps)`: advanced by `jumps` times `pcgJump`. -/
def jumped (s : PCG64) (jumps : Nat := 1) : PCG64 := s.advance (pcgJump * jumps)

instance : BitGenerator PCG64 where
  next64 := next64
  next32 s := match s.buffer with
    | some x => (x, { s with buffer := none })
    | none => let (x, s) := s.next64; (x.toUInt32, { s with buffer := some (x >>> 32).toUInt32 })
  nextDouble s := let (x, s) := s.next64; (uint64ToDouble x, s)

end PCG64

/-- NumPy's `PCG64DXSM`: as `PCG64` with a 64-bit multiplier and the DXSM output function. -/
structure PCG64DXSM where
  /-- The state. -/
  state : U128
  /-- The increment, odd. -/
  inc : U128
  /-- The high half of the last 64-bit word, if `next32` hasn't used it yet. -/
  buffer : Option UInt32 := none

namespace PCG64DXSM

/-- The multiplier `0xda942042e4dd58b5`. -/
@[inline] def mult : UInt64 := 0xda942042e4dd58b5

/-- One step of the generator. -/
@[inline] def step (s : PCG64DXSM) : PCG64DXSM :=
  { s with state := (s.state.mul64 mult).add s.inc }

/-- `pcg64_set_seed`: the state and increment from the seed words `initstate` and `initseq`. NumPy
seeds `PCG64DXSM` as it seeds `PCG64`, with the 128-bit multiplier, not with `pcg_cm_srandom_r`. -/
def ofSeed (initstate initseq : U128) : PCG64DXSM :=
  let s := PCG64.ofSeed initstate initseq
  ⟨s.state, s.inc, none⟩

/-- `PCG64DXSM(seed)`: seeded from the four 64-bit words of `seed.generateState64 4`. -/
def ofSeedSequence (seed : SeedSequence) : PCG64DXSM :=
  let v := seed.generateState64 4
  ofSeed ⟨v[0]!, v[1]!⟩ ⟨v[2]!, v[3]!⟩

/-- `PCG64DXSM(n)`. -/
def new (n : Nat) : PCG64DXSM := ofSeedSequence (.ofNat n)

/-- `next_uint64`: the DXSM output of the state, then step. -/
@[inline] def next64 (s : PCG64DXSM) : UInt64 × PCG64DXSM :=
  let lo := s.state.lo ||| 1
  let hi := s.state.hi
  let hi := hi ^^^ hi >>> 32
  let hi := hi * mult
  let hi := hi ^^^ hi >>> 48
  (hi * lo, s.step)

/-- `advance(delta)`: as `delta` steps, in `O(log delta)` steps; clears the buffered word. -/
def advance (s : PCG64DXSM) (delta : Nat) : PCG64DXSM :=
  ⟨.ofNat (advanceLCG128 s.state.toNat mult.toNat s.inc.toNat (delta % 2 ^ 128)), s.inc, none⟩

/-- `jumped(jumps)`: advanced by `jumps` times `pcgJump`. -/
def jumped (s : PCG64DXSM) (jumps : Nat := 1) : PCG64DXSM := s.advance (pcgJump * jumps)

instance : BitGenerator PCG64DXSM where
  next64 := next64
  next32 s := match s.buffer with
    | some x => (x, { s with buffer := none })
    | none => let (x, s) := s.next64; (x.toUInt32, { s with buffer := some (x >>> 32).toUInt32 })
  nextDouble s := let (x, s) := s.next64; (uint64ToDouble x, s)

end PCG64DXSM

/-- NumPy's `SFC64`: four 64-bit words, the last one a counter, and a buffered 32-bit word. -/
structure SFC64 where
  /-- First word. -/
  a : UInt64
  /-- Second word. -/
  b : UInt64
  /-- Third word. -/
  c : UInt64
  /-- Counter. -/
  w : UInt64
  /-- The high half of the last 64-bit word, if `next32` hasn't used it yet. -/
  buffer : Option UInt32 := none

namespace SFC64

/-- `next_uint64`. -/
@[inline] def next64 (s : SFC64) : UInt64 × SFC64 :=
  let t := s.a + s.b + s.w
  (t, ⟨s.b ^^^ s.b >>> 11, s.c + (s.c <<< 3), (s.c <<< 24 ||| s.c >>> 40) + t, s.w + 1, s.buffer⟩)

/-- `sfc64_set_seed`: the first three words from the seed, the counter `1`, then 12 steps. -/
def ofSeed (a b c : UInt64) : SFC64 :=
  loop ⟨a, b, c, 1, none⟩ 12
where
  /-- `n` steps. -/
  loop (s : SFC64) : Nat → SFC64
    | 0 => s
    | n+1 => loop s.next64.2 n

/-- `SFC64(seed)`: seeded from the three 64-bit words of `seed.generateState64 3`. -/
def ofSeedSequence (seed : SeedSequence) : SFC64 :=
  let v := seed.generateState64 3
  ofSeed v[0]! v[1]! v[2]!

/-- `SFC64(n)`. -/
def new (n : Nat) : SFC64 := ofSeedSequence (.ofNat n)

instance : BitGenerator SFC64 where
  next64 := next64
  next32 s := match s.buffer with
    | some x => (x, { s with buffer := none })
    | none => let (x, s) := s.next64; (x.toUInt32, { s with buffer := some (x >>> 32).toUInt32 })
  nextDouble s := let (x, s) := s.next64; (uint64ToDouble x, s)

end SFC64

/-- NumPy's `MT19937` bit generator: a Mersenne Twister, and a first tempered word to output before
it, which comes from `SeedSequence` seeding. -/
structure MT19937 where
  /-- The Mersenne Twister. -/
  mt : MersenneTwister.MT19937
  /-- The next output, if it doesn't come from `mt`. -/
  first : Option UInt32 := none

namespace MT19937
open MersenneTwister

/-- `MT19937(seed)`: the 624 words of `seed.generateState 624`, the first one replaced by
`0x80000000`, at position 623. NumPy outputs the last word before twisting the state for the first
time. -/
def ofSeedSequence (seed : SeedSequence) : MT19937 :=
  let v := seed.generateState 624
  let v := v.set! 0 0x80000000
  if h : v.size = 624 then
    ⟨.ofVector ⟨v, h⟩ 0, some (MersenneTwister.MT19937.temper v[623])⟩
  else ⟨.init, none⟩

/-- `MT19937(n)`. -/
def new (n : Nat) : MT19937 := ofSeedSequence (.ofNat n)

/-- `MT19937()._legacy_seeding(n)` for `n < 2 ^ 32`, the seeding of `RandomState(n)`: the reference
`init_genrand`, as `std::mt19937(n)`. -/
def legacy (n : UInt32) : MT19937 := ⟨.init n, none⟩

/-- `MT19937()._legacy_seeding(key)` for an array `key` of words: the reference
`init_by_array`. -/
def legacyArray (key : Array UInt32) : MT19937 := ⟨.initByArray key, none⟩

/-- `next_uint32`. -/
@[inline] def next32 (s : MT19937) : UInt32 × MT19937 :=
  match s.first with
  | some x => (x, { s with first := none })
  | none => let (x, mt) := s.mt.next; (x, { s with mt })

instance : BitGenerator MT19937 where
  next32 := next32
  next64 s :=
    let (a, s) := s.next32
    let (b, s) := s.next32
    (a.toUInt64 <<< 32 ||| b.toUInt64, s)
  nextDouble s :=
    let (a, s) := s.next32
    let (b, s) := s.next32
    (((a >>> 5).toFloat * 67108864.0 + (b >>> 6).toFloat) / 9007199254740992.0, s)

end MT19937

/-- NumPy's `Philox` bit generator: Philox4x64-10 and a buffered 32-bit word. -/
structure Philox where
  /-- The generator. -/
  philox : Random.Philox.Philox4x64
  /-- The high half of the last 64-bit word, if `next32` hasn't used it yet. -/
  buffer : Option UInt32 := none

namespace Philox

/-- `Philox(key=key, counter=counter)`: NumPy increments the 256-bit counter before each block, so
the first block is that of `counter + 1`. -/
def ofKey (key : Nat) (counter : Nat := 0) : Philox :=
  let c := (counter + 1) % 2 ^ 256
  let w (i : Nat) : UInt64 := (c / 2 ^ (64 * i)).toUInt64
  ⟨.ofKey #v[key.toUInt64, (key / 2 ^ 64).toUInt64] #v[w 0, w 1, w 2, w 3], none⟩

/-- `Philox(seed)`: the key is the two 64-bit words of `seed.generateState64 2`, the counter `0`. -/
def ofSeedSequence (seed : SeedSequence) : Philox :=
  let v := seed.generateState64 2
  ofKey (v[0]!.toNat + v[1]!.toNat * 2 ^ 64)

/-- `Philox(n)`. -/
def new (n : Nat) : Philox := ofSeedSequence (.ofNat n)

instance : BitGenerator Philox where
  next64 s := let (x, philox) := s.philox.next; (x, { s with philox })
  next32 s := match s.buffer with
    | some x => (x, { s with buffer := none })
    | none =>
      let (x, philox) := s.philox.next
      (x.toUInt32, ⟨philox, some (x >>> 32).toUInt32⟩)
  nextDouble s := let (x, philox) := s.philox.next; (uint64ToDouble x, { s with philox })

end Philox

end Random.NumPy
