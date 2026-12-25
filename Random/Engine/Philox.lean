/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine

public section

/-! # Philox

Generic implementation of the Philox counter-based pseudorandom number generators of Salmon,
Moraes, Dror and Shaw (2011).

The core of Philox is a keyed bijection `Config.philox` on blocks of `n = 2` or `n = 4` words of
`w` bits: each output block is a function of a key and a counter alone, so any part of the output
stream can be computed directly. The engine `State` follows `std::philox_engine` from C++26: it
holds a key, a counter and a block of buffered outputs, and generates the next block when the
buffer is used up. With the configurations `philox4x32` and `philox4x64` the outputs agree with
`std::philox4x32` and `std::philox4x64`, and `Config.philox` agrees with the `philox4x32_R`,
`philox4x64_R`, `philox2x32_R` and `philox2x64_R` functions of the Random123 library. A
`Std.Stream` interface is provided.

Use `philox4x32.init seed` to create a Philox4x32-10 PRNG with a 32-bit seed value; use
`philox4x64.init seed` to create a Philox4x64-10 PRNG with a 64-bit seed value. If omitted, the
C++ default seed `20111115` is used. Use `Config.ofKey` to start from a full key and counter.

Sample usage:
```
import Random.Engine.Philox

open Random.Philox

#eval philox4x32.init.next.1 -- 0xd5d57efc#32
```

### References:

- Salmon, John K.; Moraes, Mark A.; Dror, Ron O. and Shaw, David E. (2011),
  [**Parallel random numbers: as easy as 1, 2, 3**](https://doi.org/10.1145/2063384.2063405),
  Proceedings of 2011 International Conference for High Performance Computing, Networking,
  Storage and Analysis (SC '11), Article 16, 1-12.

- ISO/IEC 14882:2026, Programming languages — C++, [rand.eng.philox].
-/

namespace Random.Philox

/--
Philox configuration.

Letters in parentheses correspond to the names used in the C++ standard [rand.eng.philox].
-/
structure Config where
  /-- Word size (`w`). -/
  wordSize : Nat
  /-- Number of words in a block (`n`), either `2` or `4`. -/
  wordCount : Nat
  /-- The number of words in a block is either `2` or `4`. -/
  wordCount_eq : wordCount = 2 ∨ wordCount = 4
  /-- Number of rounds (`r`). -/
  roundCount : Nat
  /-- Round multipliers (`M`). -/
  multipliers : Vector (BitVec wordSize) (wordCount / 2)
  /-- Key increments between rounds (`C`), also called Weyl constants. -/
  roundConsts : Vector (BitVec wordSize) (wordCount / 2)
  /-- Default seed value. -/
  defaultSeed : BitVec wordSize := 20111115

namespace Config
variable (cfg : Config)

/-- Number of words in a key, half the number of words in a block. -/
abbrev keyCount : Nat := cfg.wordCount / 2

/-- Type of Philox blocks: counters and outputs. -/
abbrev Block := Vector (BitVec cfg.wordSize) cfg.wordCount

/-- Type of Philox keys. -/
abbrev Key := Vector (BitVec cfg.wordSize) cfg.keyCount

theorem zero_lt_keyCount : 0 < cfg.keyCount := by
  have := cfg.wordCount_eq; simp only [keyCount]; lia

theorem wordCount_eq_two_mul : cfg.wordCount = 2 * cfg.keyCount := by
  have := cfg.wordCount_eq; simp only [keyCount]; lia

end Config

/-- High half of the product of two words. -/
@[expose] def mulHi (a b : BitVec w) : BitVec w := .ofNat w ((a.toNat * b.toNat) >>> w)

namespace Config
variable {cfg : Config}

/-- One Philox round with the given round key. -/
@[expose] def round (key : cfg.Key) (x : cfg.Block) : cfg.Block :=
  Vector.ofFn fun j =>
    have := cfg.wordCount_eq_two_mul
    have := j.isLt
    let k : Fin cfg.keyCount := ⟨j.val / 2, by lia⟩
    -- the words of the pair `k` after the permutation `f_n` of the C++ standard
    let a := x[if cfg.wordCount = 4 then 2 - 2 * k.val else 0]'(by split <;> lia)
    let b := x[2 * k.val + 1]'(by simp only [k]; lia)
    if j.val % 2 = 0 then mulHi a cfg.multipliers[k] ^^^ key[k] ^^^ b
    else a * cfg.multipliers[k]

/-- The Philox bijection: apply `cfg.roundCount` rounds to a counter block, bumping the key by
the round constants between rounds. -/
@[expose] def philox (cfg : Config) (key : cfg.Key) (ctr : cfg.Block) : cfg.Block :=
  loop cfg.roundCount key ctr
where
  /-- Apply a number of rounds starting with the given round key. -/
  loop : Nat → cfg.Key → cfg.Block → cfg.Block
    | 0, _, x => x
    | r+1, key, x => loop r (key.zipWith (· + ·) cfg.roundConsts) (round key x)

/-- Increment a counter block, seen as a little-endian number of `cfg.wordCount` words. -/
@[expose] def incr (x : cfg.Block) : cfg.Block :=
  loop 0 x
where
  /-- Increment from the word at index `j`, propagating the carry. -/
  loop (j : Nat) (x : cfg.Block) : cfg.Block :=
    if h : j < cfg.wordCount then
      let y := x[j] + 1
      let x := x.set j y
      if y = 0 then loop (j+1) x else x
    else x
  termination_by cfg.wordCount - j

end Config

/-- Philox engine state. -/
structure State (cfg : Config) where
  /-- Key. -/
  key : cfg.Key
  /-- Counter of the next block. -/
  counter : cfg.Block
  /-- Current block of outputs. -/
  output : cfg.Block
  /-- Index of the last output used. -/
  index : Fin cfg.wordCount

namespace Config

/-- The last index of a block. -/
abbrev lastIndex (cfg : Config) : Fin cfg.wordCount :=
  ⟨cfg.wordCount - 1, by have := cfg.wordCount_eq; lia⟩

/-- Philox engine with the given key and starting counter (default `0`). The first output is the
first word of `cfg.philox key counter`. -/
@[expose] def ofKey (cfg : Config) (key : cfg.Key) (counter : cfg.Block := 0) : State cfg :=
  ⟨key, counter, 0, cfg.lastIndex⟩

/-- Philox engine initialization given an optional seed: the key is the seed followed by zeros
and the counter is `0`, as for the C++ `std::philox_engine`. -/
@[expose] def init (cfg : Config) (seed : BitVec cfg.wordSize := cfg.defaultSeed) : State cfg :=
  cfg.ofKey (Vector.ofFn fun k => if k.val = 0 then seed else 0)

end Config

/-- Philox iteration. -/
@[expose] protected def State.next (s : State cfg) : BitVec cfg.wordSize × State cfg :=
  if h : s.index.val + 1 < cfg.wordCount then
    let i : Fin cfg.wordCount := ⟨s.index.val + 1, h⟩
    (s.output[i], { s with index := i })
  else
    let y := cfg.philox s.key s.counter
    have : 0 < cfg.wordCount := by have := cfg.wordCount_eq; lia
    (y[0], ⟨s.key, Config.incr s.counter, y, ⟨0, this⟩⟩)

/-- Update the state by a number of generation steps (default 1). -/
@[expose] protected def State.update (s : State cfg) : (steps : Nat := 1) → State cfg
  | 0 => s
  | steps+1 => s.next.2.update steps

instance (cfg) : Std.Stream (State cfg) (BitVec cfg.wordSize) where
  next? s := s.next

instance (cfg) : Engine (State cfg) (BitVec cfg.wordSize) where
  next := State.next
  toNat := BitVec.toNat
  min := 0
  max := .allOnes cfg.wordSize

/-- Philox4x32-10 configuration, as for C++ `std::philox4x32`. -/
@[expose, reducible] def philox4x32 : Config where
  wordSize := 32
  wordCount := 4
  wordCount_eq := .inr rfl
  roundCount := 10
  multipliers := #v[0xCD9E8D57, 0xD2511F53]
  roundConsts := #v[0x9E3779B9, 0xBB67AE85]

/-- Philox4x64-10 configuration, as for C++ `std::philox4x64`. -/
@[expose, reducible] def philox4x64 : Config where
  wordSize := 64
  wordCount := 4
  wordCount_eq := .inr rfl
  roundCount := 10
  multipliers := #v[0xCA5A826395121157, 0xD2E7470EE14C6C93]
  roundConsts := #v[0x9E3779B97F4A7C15, 0xBB67AE8584CAA73B]

/-- Philox2x32-10 configuration, as for Random123 `philox2x32`. -/
@[expose, reducible] def philox2x32 : Config where
  wordSize := 32
  wordCount := 2
  wordCount_eq := .inl rfl
  roundCount := 10
  multipliers := #v[0xD256D193]
  roundConsts := #v[0x9E3779B9]

/-- Philox2x64-10 configuration, as for Random123 `philox2x64`. -/
@[expose, reducible] def philox2x64 : Config where
  wordSize := 64
  wordCount := 2
  wordCount_eq := .inl rfl
  roundCount := 10
  multipliers := #v[0xD2B74407B1CE6E93]
  roundConsts := #v[0x9E3779B97F4A7C15]
