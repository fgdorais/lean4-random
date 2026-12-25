/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.MersenneTwister.MT19937
public import Random.Engine.PCG.Fast
public import Random.Engine.Philox.Philox4
public import Random.Engine.SFC
public import Random.Seed.InitByArray
public import Random.Seed.SeedSequence
public import Random.Uniform.Bits
public import Random.Uniform.Float

public section

/-! # NumPy's bit generators

The bit generators of `numpy.random`, seeded as NumPy seeds them, through `SeedSequence`, on the
engines of `Random.Engine`:

- `PCG64`, the default bit generator of `numpy.random.default_rng`: `PCG.PCG64`.
- `PCG64DXSM`: `PCG.PCG64DXSM`, which NumPy seeds as `PCG64`, with the 128-bit multiplier.
- `SFC64`: `Random.SFC64`.
- `MT19937`: `MersenneTwister.MT19937`, seeded from `SeedSequence`, or with NumPy's legacy seeding.
- `Philox`: `Philox.Philox4x64`, whose counter NumPy increments before each block.

The class `BitGenerator` gives the three ways in which NumPy's `Generator` reads them: 64-bit words,
32-bit words and doubles in `[0, 1)`. As in NumPy, the 64-bit generators make 32-bit words from the
low and then the high half of a 64-bit word, and their doubles are `Uniform.float53`; `MT19937`
makes 64-bit words from two 32-bit words, the first one high, and its doubles from two 32-bit words,
as Python's `random.random()`.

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

/-- A 64-bit engine with NumPy's buffer of the high half of a 64-bit word, for `next_uint32`. -/
structure Buffered (σ : Type) where
  /-- The engine. -/
  engine : σ
  /-- The high half of the last 64-bit word, if `next32` hasn't used it yet. -/
  buffer : Option UInt32 := none

instance [Engine σ UInt64] : BitGenerator (Buffered σ) where
  next64 s := let (x, e) := Engine.next s.engine; (x, { s with engine := e })
  next32 s := match s.buffer with
    | some x => (x, { s with buffer := none })
    | none => let (x, e) := Engine.next s.engine; (x.toUInt32, ⟨e, some (x >>> 32).toUInt32⟩)
  nextDouble s := let (x, e) := Engine.next s.engine; (Uniform.float53 x, { s with engine := e })

/-- The jump of `jumped()`: `(φ - 1) 2¹²⁸` for the golden ratio `φ`. -/
def pcgJump : Nat := 0x9e3779b97f4a7c15f39cc0605cedc835

/-- NumPy's `PCG64`. -/
abbrev PCG64 := Buffered PCG.PCG64

namespace PCG64

/-- `pcg64_set_seed`: `srandom(initstate, initseq)`. -/
def ofSeed (initstate initseq : PCG.U128) : PCG64 := ⟨.seed initstate initseq, none⟩

/-- `PCG64(seed)`: seeded from the four 64-bit words of `seed.generateState64 4`. -/
def ofSeedSequence (seed : SeedSequence) : PCG64 :=
  let v := seed.generateState64 4
  ofSeed ⟨v[0]!, v[1]!⟩ ⟨v[2]!, v[3]!⟩

/-- `PCG64(n)`, the bit generator of `numpy.random.default_rng(n)`. -/
def new (n : Nat) : PCG64 := ofSeedSequence (.ofNat n)

/-- `next_uint64`. -/
@[inline] def next64 (s : PCG64) : UInt64 × PCG64 := BitGenerator.next64 s

/-- `advance(delta)`: as `delta` steps; clears the buffered word. -/
def advance (s : PCG64) (delta : Nat) : PCG64 := ⟨s.engine.advance delta, none⟩

/-- `jumped(jumps)`: advanced by `jumps` times `pcgJump`. -/
def jumped (s : PCG64) (jumps : Nat := 1) : PCG64 := s.advance (pcgJump * jumps)

end PCG64

/-- NumPy's `PCG64DXSM`. -/
abbrev PCG64DXSM := Buffered PCG.PCG64DXSM

namespace PCG64DXSM

/-- `pcg64_set_seed`: NumPy seeds `PCG64DXSM` as it seeds `PCG64`, with the 128-bit multiplier, not
with `pcg_cm_srandom_r`. -/
def ofSeed (initstate initseq : PCG.U128) : PCG64DXSM :=
  let s := PCG.PCG64.seed initstate initseq
  ⟨⟨s.state, s.increment⟩, none⟩

/-- `PCG64DXSM(seed)`: seeded from the four 64-bit words of `seed.generateState64 4`. -/
def ofSeedSequence (seed : SeedSequence) : PCG64DXSM :=
  let v := seed.generateState64 4
  ofSeed ⟨v[0]!, v[1]!⟩ ⟨v[2]!, v[3]!⟩

/-- `PCG64DXSM(n)`. -/
def new (n : Nat) : PCG64DXSM := ofSeedSequence (.ofNat n)

/-- `next_uint64`. -/
@[inline] def next64 (s : PCG64DXSM) : UInt64 × PCG64DXSM := BitGenerator.next64 s

/-- `advance(delta)`: as `delta` steps; clears the buffered word. -/
def advance (s : PCG64DXSM) (delta : Nat) : PCG64DXSM := ⟨s.engine.advance delta, none⟩

/-- `jumped(jumps)`: advanced by `jumps` times `pcgJump`. -/
def jumped (s : PCG64DXSM) (jumps : Nat := 1) : PCG64DXSM := s.advance (pcgJump * jumps)

end PCG64DXSM

/-- NumPy's `SFC64`. -/
abbrev SFC64 := Buffered Random.SFC64

namespace SFC64

/-- `SFC64(seed)`: seeded from the three 64-bit words of `seed.generateState64 3`. -/
def ofSeedSequence (seed : SeedSequence) : SFC64 :=
  let v := seed.generateState64 3
  ⟨.init v[0]! v[1]! v[2]!, none⟩

/-- `SFC64(n)`. -/
def new (n : Nat) : SFC64 := ofSeedSequence (.ofNat n)

/-- `next_uint64`. -/
@[inline] def next64 (s : SFC64) : UInt64 × SFC64 := BitGenerator.next64 s

end SFC64

/-- NumPy's `Philox`: Philox4x64-10. -/
abbrev Philox := Buffered Random.Philox.Philox4x64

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

end Philox

/-- NumPy's `MT19937` bit generator: a Mersenne Twister, and a first tempered word to output before
it, which comes from `SeedSequence` seeding. -/
structure MT19937 where
  /-- The Mersenne Twister. -/
  mt : MersenneTwister.MT19937
  /-- The next output, if it doesn't come from `mt`. -/
  first : Option UInt32 := none

namespace MT19937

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

/-- The words of `next32` as natural numbers. -/
@[inline] def word (s : MT19937) : Nat × MT19937 := let (x, s) := s.next32; (x.toNat, s)

instance : BitGenerator MT19937 where
  next32 := next32
  next64 s := let (x, s) := Uniform.highFirst word 32 64 s; (x.toUInt64, s)
  nextDouble s :=
    let (a, s) := s.next32
    let (b, s) := s.next32
    (Uniform.dyadic ((a >>> 5).toNat * 2 ^ 26 + (b >>> 6).toNat) 53, s)

end MT19937

end Random.NumPy
