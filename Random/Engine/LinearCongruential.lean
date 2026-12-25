/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine

public section

/-! # Linear congruential generators

Generic implementation of linear congruential generators `x ↦ (a * x + c) % m`, following
`std::linear_congruential_engine` from C++ [rand.eng.lcong]: the output is the new state. The
configurations `minstd_rand0` and `minstd_rand` agree with `std::minstd_rand0` and
`std::minstd_rand`, the "minimal standard" generators of Park and Miller (1988, 1993), and
`rand48` is the 48-bit generator of POSIX's `drand48` and Java's `java.util.Random`. A
`Std.Stream` interface is provided.

Use `minstd_rand.init seed` to create a generator; if omitted, the C++ default seed `1` is used.

Sample usage:
```
import Random.Engine.LinearCongruential

open Random.LinearCongruential

#eval minstd_rand.init.next.1 -- 0x0000bc8f#32
```

### References:

- Park, Stephen K. and Miller, Keith W. (1988),
  [**Random number generators: good ones are hard to find**](https://doi.org/10.1145/63039.63042),
  Commun. ACM 31, No. 10, 1192-1201.

- Park, Stephen K.; Miller, Keith W. and Stockmeyer, Paul K. (1993),
  **Technical correspondence**, Commun. ACM 36, No. 7, 105-110.

- ISO/IEC 14882:2026, Programming languages — C++, [rand.eng.lcong].
-/

namespace Random.LinearCongruential

/--
Linear congruential generator configuration.

Letters in parentheses correspond to the names used in the C++ standard [rand.eng.lcong].
-/
structure Config where
  /-- Word size of the outputs. -/
  wordSize : Nat
  /-- Modulus (`m`). -/
  modulus : Nat
  /-- The modulus is positive. -/
  zero_lt_modulus : 0 < modulus
  /-- The modulus is at most `2 ^ wordSize`, so states fit in a word. -/
  modulus_le : modulus ≤ 2 ^ wordSize
  /-- Multiplier (`a`). -/
  multiplier : Nat
  /-- Increment (`c`). -/
  increment : Nat
  /-- Default seed value. -/
  defaultSeed : Nat := 1

/-- Linear congruential generator state. -/
structure State (cfg : Config) where
  /-- Current value. -/
  value : Fin cfg.modulus

namespace Config

/-- Initialization given an optional seed: the state is `seed % m`, except that `1` is used
instead of `0` when the increment is `0 % m`, as for the C++ `std::linear_congruential_engine`. -/
@[expose] def init (cfg : Config) (seed : Nat := cfg.defaultSeed) : State cfg :=
  if cfg.increment % cfg.modulus = 0 ∧ seed % cfg.modulus = 0 then
    ⟨⟨1 % cfg.modulus, Nat.mod_lt _ cfg.zero_lt_modulus⟩⟩
  else
    ⟨⟨seed % cfg.modulus, Nat.mod_lt _ cfg.zero_lt_modulus⟩⟩

/-- Smallest possible output: `1` if the increment is `0`, `0` otherwise. -/
@[expose] def min (cfg : Config) : BitVec cfg.wordSize := if cfg.increment = 0 then 1 else 0

/-- Largest possible output: `m - 1`. -/
@[expose] def max (cfg : Config) : BitVec cfg.wordSize := .ofNat cfg.wordSize (cfg.modulus - 1)

end Config

/-- Linear congruential iteration: the output is the new state. -/
@[expose] protected def State.next (s : State cfg) : BitVec cfg.wordSize × State cfg :=
  let x := (cfg.multiplier * s.value.val + cfg.increment) % cfg.modulus
  (.ofNat cfg.wordSize x, ⟨⟨x, Nat.mod_lt _ cfg.zero_lt_modulus⟩⟩)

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

/-- Configuration of the "minimal standard" generators of Park and Miller (1988): multiplier `a`,
increment `0`, modulo the Mersenne prime `2 ^ 31 - 1`. -/
@[expose] def minstd (a : Nat) : Config where
  wordSize := 32
  modulus := 2147483647
  zero_lt_modulus := by decide
  modulus_le := by decide
  multiplier := a
  increment := 0

/-- Configuration of `std::minstd_rand0`: Park and Miller's original multiplier `16807`. -/
@[expose] def minstd_rand0 : Config := minstd 16807

/-- Configuration of `std::minstd_rand`: Park, Miller and Stockmeyer's revised multiplier
`48271`. -/
@[expose] def minstd_rand : Config := minstd 48271

/-- Configuration of the 48-bit generator `x ↦ (0x5DEECE66D * x + 11) % 2 ^ 48` of the POSIX
`drand48` family and Java's `java.util.Random`, with the default seed of `drand48`. -/
@[expose] def rand48 : Config where
  wordSize := 48
  modulus := 2 ^ 48
  zero_lt_modulus := by decide
  modulus_le := by decide
  multiplier := 0x5DEECE66D
  increment := 11
  defaultSeed := 0x1234ABCD330E

end Random.LinearCongruential
