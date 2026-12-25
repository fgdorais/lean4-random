/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine

public section

/-! # Additive lagged Fibonacci generators

Generic implementation of additive lagged Fibonacci generators
`x n = x (n - r) + x (n - s) mod 2 ^ w` with lags `0 < s < r`: the output is the new word. The
configuration `glibc_random` has the lags `31` and `3` of the default generator of glibc's
`random()` (its `TYPE_3`), whose output is the new word shifted right by one bit.

The state is the last `r` words in a ring, with the index of the oldest one, `x (n - r)`.

Sample usage:
```
import Random.Engine.LaggedFibonacci

open Random.LaggedFibonacci

#eval (State.ofVector (cfg := glibc_random) (.ofFn (BitVec.ofNat 32 ·.val))).next.1 -- 0x0000001c#32
```

### References:

- Knuth, Donald E. (1997), **The Art of Computer Programming, Volume 2: Seminumerical
  Algorithms**, 3rd edition, Addison-Wesley, §3.2.2.
-/

namespace Random.LaggedFibonacci

/-- Additive lagged Fibonacci generator configuration. -/
structure Config where
  /-- Word size (`w`). -/
  wordSize : Nat
  /-- Long lag (`r`). -/
  longLag : Nat
  /-- Short lag (`s`). -/
  shortLag : Nat
  /-- The short lag is positive. -/
  zero_lt_shortLag : 0 < shortLag
  /-- The short lag is less than the long lag. -/
  shortLag_lt_longLag : shortLag < longLag

/-- Additive lagged Fibonacci generator state. -/
structure State (cfg : Config) where
  /-- The last `r` words, in a ring. -/
  data : Vector (BitVec cfg.wordSize) cfg.longLag
  /-- The index of the oldest word. -/
  index : Fin cfg.longLag

namespace State
variable {cfg : Config}

/-- The state with the words `v`, oldest first. -/
@[expose] def ofVector (v : Vector (BitVec cfg.wordSize) cfg.longLag) : State cfg :=
  ⟨v, ⟨0, Nat.lt_trans cfg.zero_lt_shortLag cfg.shortLag_lt_longLag⟩⟩

/-- The next word `x (n - r) + x (n - s)`, which replaces `x (n - r)`, and the next state. -/
@[expose] protected def next (s : State cfg) : BitVec cfg.wordSize × State cfg :=
  let r := cfg.longLag
  let j : Fin r := ⟨(s.index.val + r - cfg.shortLag) % r, Nat.mod_lt _ s.index.pos⟩
  let x := s.data[s.index] + s.data[j]
  (x, ⟨s.data.set s.index x, ⟨(s.index.val + 1) % r, Nat.mod_lt _ s.index.pos⟩⟩)

/-- Update the state by a number of generation steps (default 1). -/
@[expose] protected def update (s : State cfg) : (steps : Nat := 1) → State cfg
  | 0 => s
  | steps+1 => s.next.2.update steps

end State

instance (cfg) : Std.Stream (State cfg) (BitVec cfg.wordSize) where
  next? s := s.next

instance (cfg) : Engine (State cfg) (BitVec cfg.wordSize) where
  next := State.next
  toNat := BitVec.toNat
  min := 0
  max := .allOnes _

/-- Configuration of glibc's `random()` (`TYPE_3`): 32-bit words with lags `31` and `3`. -/
@[expose] def glibc_random : Config where
  wordSize := 32
  longLag := 31
  shortLag := 3
  zero_lt_shortLag := by decide
  shortLag_lt_longLag := by decide

end Random.LaggedFibonacci
