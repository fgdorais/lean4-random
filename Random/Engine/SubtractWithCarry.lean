/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.LinearCongruential

public section

/-! # Subtract-with-carry generators

Generic implementation of the subtract-with-carry generators of Marsaglia and Zaman (1991),
following `std::subtract_with_carry_engine` from C++ [rand.eng.sub]: with words of `w` bits, a
short lag `s` and a long lag `r`, the next word is `X[i-s] - X[i-r] - c` modulo `2 ^ w`, and the
carry `c` is `1` when that difference is negative. The configurations `ranlux24_base` and
`ranlux48_base` agree with `std::ranlux24_base` and `std::ranlux48_base`; they are the base
generators of the RANLUX generators of Lüscher (1994) and James (1994), see `Random.Engine.DiscardBlock`.
A `Std.Stream` interface is provided.

Use `ranlux24_base.init seed` to create a generator. The seed is spread over the state with the
linear congruential generator `x ↦ 40014 * x % 2147483563`, as in C++; if omitted, or `0`, the C++
default seed `19780503` is used.

Sample usage:
```
import Random.Engine.SubtractWithCarry

open Random.SubtractWithCarry

#eval ranlux24_base.init.next.1 -- 0xe57b2c#24
```

### References:

- Marsaglia, George and Zaman, Arif (1991),
  [**A new class of random number generators**](https://doi.org/10.1214/aoap/1177005878),
  Ann. Appl. Probab. 1, No. 3, 462-480.

- Lüscher, Martin (1994),
  [**A portable high-quality random number generator for lattice field theory simulations**](https://doi.org/10.1016/0010-4655(94)90232-1),
  Comput. Phys. Commun. 79, No. 1, 100-110.

- ISO/IEC 14882:2026, Programming languages — C++, [rand.eng.sub].
-/

namespace Random.SubtractWithCarry

/--
Subtract-with-carry generator configuration.

Letters in parentheses correspond to the names used in the C++ standard [rand.eng.sub].
-/
structure Config where
  /-- Word size (`w`). -/
  wordSize : Nat
  /-- Short lag (`s`). -/
  shortLag : Nat
  /-- Long lag (`r`), the number of words in the state. -/
  longLag : Nat
  /-- The short lag is positive. -/
  zero_lt_shortLag : 0 < shortLag
  /-- The short lag is less than the long lag. -/
  shortLag_lt_longLag : shortLag < longLag
  /-- Default seed value. -/
  defaultSeed : Nat := 19780503

/-- Subtract-with-carry generator state: the last `r` words, in a circular buffer, and the
carry. -/
structure State (cfg : Config) where
  /-- The last `r` words. -/
  data : Vector (BitVec cfg.wordSize) cfg.longLag
  /-- Carry. -/
  carry : Bool
  /-- Index of the oldest word, `X[i-r]`, which is replaced by the next word. -/
  index : Fin cfg.longLag

namespace Config
variable (cfg : Config)

theorem zero_lt_longLag : 0 < cfg.longLag :=
  Nat.lt_trans cfg.zero_lt_shortLag cfg.shortLag_lt_longLag

/-- The linear congruential generator used for seeding. -/
@[expose, reducible] def seeder : LinearCongruential.Config where
  wordSize := 32
  modulus := 2147483563
  zero_lt_modulus := by decide
  modulus_le := by decide
  multiplier := 40014
  increment := 0

/-- Initialization given an optional seed, as for the C++ `std::subtract_with_carry_engine`: each
word is made from `⌈w / 32⌉` consecutive outputs `z₀, z₁, …` of the generator `seeder`, as
`z₀ + z₁ * 2 ^ 32 + ⋯` modulo `2 ^ w`, and the carry is set when the last word is `0`. A seed of
`0` stands for the default seed. -/
@[expose] def init (seed : Nat := 0) : State cfg :=
  let seed := if seed = 0 then cfg.defaultSeed else seed % 2147483563
  let data := words (seeder.init seed) (.emptyWithCapacity cfg.longLag)
  have : 0 < cfg.longLag := cfg.zero_lt_longLag
  ⟨data, data[cfg.longLag - 1] == 0, ⟨0, this⟩⟩
where
  /-- Make a word from `n` outputs of the seeder, least significant first. -/
  word (e : LinearCongruential.State seeder) : (n : Nat) → BitVec cfg.wordSize ×
      LinearCongruential.State seeder
    | 0 => (0, e)
    | n+1 =>
      let (z, e) := e.next
      let (x, e) := word e n
      (z.setWidth cfg.wordSize + x <<< 32, e)
  /-- Make the remaining words of the state. -/
  words (e : LinearCongruential.State seeder) (v : Array (BitVec cfg.wordSize)) :
      Vector (BitVec cfg.wordSize) cfg.longLag :=
    if h : v.size < cfg.longLag then
      let (x, e) := word e ((cfg.wordSize + 31) / 32)
      words e (v.push x)
    else if h : v.size = cfg.longLag then ⟨v, h⟩ else
      have : 0 < cfg.longLag := cfg.zero_lt_longLag
      Vector.replicate cfg.longLag 0 -- unreachable
  termination_by cfg.longLag - v.size

/-- Smallest possible output: `0`. -/
@[expose] def min : BitVec cfg.wordSize := 0

/-- Largest possible output: `2 ^ w - 1`. -/
@[expose] def max : BitVec cfg.wordSize := .allOnes cfg.wordSize

end Config

/-- Subtract-with-carry iteration. -/
@[expose] protected def State.next (s : State cfg) : BitVec cfg.wordSize × State cfg :=
  have := cfg.shortLag_lt_longLag
  let i := s.index
  let j : Fin cfg.longLag := ⟨(i.val + (cfg.longLag - cfg.shortLag)) % cfg.longLag,
    Nat.mod_lt _ cfg.zero_lt_longLag⟩
  let xr := s.data[i]
  let xs := s.data[j]
  let c : BitVec cfg.wordSize := if s.carry then 1 else 0
  let y := xs - xr - c
  let i' : Fin cfg.longLag := ⟨(i.val + 1) % cfg.longLag, Nat.mod_lt _ cfg.zero_lt_longLag⟩
  (y, ⟨s.data.set i y, xs.toNat < xr.toNat + c.toNat, i'⟩)

/-- Update the state by a number of generation steps (default 1). -/
@[expose] protected def State.update (s : State cfg) : (steps : Nat := 1) → State cfg
  | 0 => s
  | steps+1 => s.next.2.update steps

instance (cfg) : Std.Stream (State cfg) (BitVec cfg.wordSize) where
  next? s := s.next

instance (cfg) : Engine (State cfg) (BitVec cfg.wordSize) where
  next := State.next
  toNat := BitVec.toNat
  min := cfg.min
  max := cfg.max

/-- Configuration of `std::ranlux24_base`: 24-bit words, lags `10` and `24`. -/
@[expose, reducible] def ranlux24_base : Config where
  wordSize := 24
  shortLag := 10
  longLag := 24
  zero_lt_shortLag := by decide
  shortLag_lt_longLag := by decide

/-- Configuration of `std::ranlux48_base`: 48-bit words, lags `5` and `12`. -/
@[expose, reducible] def ranlux48_base : Config where
  wordSize := 48
  shortLag := 5
  longLag := 12
  zero_lt_shortLag := by decide
  shortLag_lt_longLag := by decide

end Random.SubtractWithCarry
