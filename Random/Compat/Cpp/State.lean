/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.DiscardBlock.Ranlux
public import Random.Engine.IndependentBits
public import Random.Engine.LinearCongruential.MinStd
public import Random.Engine.MersenneTwister.MT19937
public import Random.Engine.ShuffleOrder.KnuthB
public import Random.Engine.SubtractWithCarry.RanluxBase

public section

/-! # Text states of C++ engines

The engines of `<random>` write their states with `os << e` and read them with `is >> e`, as decimal
numbers separated by spaces. `Cpp.toText` and `Cpp.ofText?` do the same, in the format of libstdc++
(GCC's C++ library), for the engines of `Random.Engine` that `<random>` has:

- `linear_congruential_engine` (`minstd_rand0`, `minstd_rand`): the current value.
- `mersenne_twister_engine` (`mt19937`, `mt19937_64`): the `n` words of the block of the reference
  implementation and the position in it (see `MersenneTwister.State.toBlock`).
- `subtract_with_carry_engine` (`ranlux24_base`, `ranlux48_base`): the `r` words, the oldest one at
  the index, then the carry and the index.
- `discard_block_engine` (`ranlux24`, `ranlux48`): the base engine, then the number of words used in
  the current block.
- `shuffle_order_engine` (`knuth_b`): the base engine, the table, then the last output.
- `independent_bits_engine`: the base engine.

The C++ standard describes the states of `mersenne_twister_engine` and
`subtract_with_carry_engine` without the position: the last `n` words, oldest first, and the carry.
libc++ (LLVM's C++ library) follows it, so its texts for these two engines differ from those of
libstdc++.

Sample usage:
```
import Random.Compat.Cpp.State

open Random Random.LinearCongruential

#eval Cpp.toText (MinStd.init.next.2 : MinStdRand) -- "48271"
#eval (Cpp.ofText? (σ := MinStdRand) "48271").map (·.next.1) -- some 182605794
```
-/

namespace Random.Cpp

/-- Numbers read from or written to a text state. -/
class TextValue (α : Type) where
  /-- The number of a value. -/
  toNat : α → Nat
  /-- The value of a number, if it is in range. -/
  ofNat? : Nat → Option α

instance : TextValue UInt32 where
  toNat := UInt32.toNat
  ofNat? n := if n < 2 ^ 32 then some n.toUInt32 else none

instance : TextValue UInt64 where
  toNat := UInt64.toNat
  ofNat? n := if n < 2 ^ 64 then some n.toUInt64 else none

instance : TextValue (BitVec w) where
  toNat := BitVec.toNat
  ofNat? n := if n < 2 ^ w then some (.ofNat w n) else none

/-- Engine states with a text state, as libstdc++ writes and reads them. -/
class TextState (σ : Type u) where
  /-- The numbers of the text state. -/
  encode : σ → Array Nat
  /-- Read a state from the start of a list of numbers, and return the rest. -/
  decode : List Nat → Option (σ × List Nat)

/-- Read a value from the start of a list of numbers. -/
@[inline] def decodeValue [TextValue α] : List Nat → Option (α × List Nat)
  | [] => none
  | n :: ns => (TextValue.ofNat? n).map (·, ns)

/-- Read `k` values from the start of a list of numbers. -/
def decodeValues [TextValue α] (k : Nat) (ns : List Nat) : Option (Vector α k × List Nat) :=
  loop k ns #[] (by simp)
where
  /-- Read `j` more values onto `acc`. -/
  loop : (j : Nat) → List Nat → (acc : Array α) → acc.size + j = k → Option (Vector α k × List Nat)
    | 0, ns, acc, h => some (⟨acc, by simpa using h⟩, ns)
    | j + 1, ns, acc, h => do
      let (x, ns) ← decodeValue ns
      loop j ns (acc.push x) (by simp; lia)

/-- The text state of `s`: its numbers separated by spaces, as `os << s` writes it. -/
def toText [TextState σ] (s : σ) : String :=
  " ".intercalate ((TextState.encode s).toList.map toString)

/-- The state of the text `t`, as `is >> s` reads it, if `t` is a text state: numbers separated by
white space, and no more of them than the state has. -/
def ofText? [TextState σ] (t : String) : Option σ := do
  let ns ← (t.splitToList Char.isWhitespace).filter (!·.isEmpty) |>.mapM String.toNat?
  match TextState.decode (σ := σ) ns with
  | some (s, []) => some s
  | _ => none

/-- `ofText?`, with the default state if `t` isn't a text state. -/
def ofText! [TextState σ] [Inhabited σ] (t : String) : σ := (ofText? t).get!

/-! ### Linear congruential engines -/

instance (cfg : LinearCongruential.Config) : TextState (LinearCongruential.State cfg) where
  encode s := #[s.value.val]
  decode
    | n :: ns => if h : n < cfg.modulus then some (⟨⟨n, h⟩⟩, ns) else none
    | [] => none

instance : TextState (LinearCongruential.MinStd a) where
  encode s := TextState.encode s.toState
  decode ns := (TextState.decode ns).map fun (s, ns) => (.ofState s, ns)

/-! ### Mersenne twisters -/

instance (cfg : MersenneTwister.Config) : TextState (MersenneTwister.State cfg) where
  encode s := let (b, p) := s.toBlock; (b.toArray.map BitVec.toNat).push p
  decode ns := do
    let (b, ns) ← decodeValues cfg.stateSize ns
    let p :: ns := ns | none
    some (.ofBlock b p, ns)

instance : TextState MersenneTwister.MT19937 where
  encode s := let (b, p) := s.toBlock; (b.toArray.map UInt32.toNat).push p
  decode ns := do
    let (b, ns) ← decodeValues 624 ns
    let p :: ns := ns | none
    some (.ofBlock b p, ns)

instance : TextState MersenneTwister.MT19937_64 where
  encode s := let (b, p) := s.toBlock; (b.toArray.map UInt64.toNat).push p
  decode ns := do
    let (b, ns) ← decodeValues 312 ns
    let p :: ns := ns | none
    some (.ofBlock b p, ns)

/-! ### Subtract with carry engines -/

instance (cfg : SubtractWithCarry.Config) : TextState (SubtractWithCarry.State cfg) where
  encode s := (s.data.toArray.map BitVec.toNat).push (if s.carry then 1 else 0) |>.push s.index
  decode ns := do
    let (d, ns) ← decodeValues cfg.longLag ns
    let c :: i :: ns := ns | none
    if c < 2 then
      if hi : i < cfg.longLag then some (⟨d, c = 1, ⟨i, hi⟩⟩, ns) else none
    else none

instance : TextState SubtractWithCarry.Ranlux24Base where
  encode s := TextState.encode s.toState
  decode ns := (TextState.decode ns).map fun (s, ns) => (.ofState s, ns)

instance : TextState SubtractWithCarry.Ranlux48Base where
  encode s := TextState.encode s.toState
  decode ns := (TextState.decode ns).map fun (s, ns) => (.ofState s, ns)

/-! ### Adaptors -/

instance [TextState σ] (cfg : DiscardBlock.Config) : TextState (DiscardBlock.State cfg σ) where
  encode s := (TextState.encode s.base).push s.count
  decode ns := do
    let (e, ns) ← TextState.decode ns
    let n :: ns := ns | none
    some (⟨e, n⟩, ns)

instance [Engine σ α] [TextState σ] [TextValue α] (cfg : ShuffleOrder.Config) :
    TextState (ShuffleOrder.State cfg σ) where
  encode s := TextState.encode s.base ++ s.table.toArray.map TextValue.toNat |>.push
    (TextValue.toNat s.last)
  decode ns := do
    let (e, ns) ← TextState.decode ns
    let (v, ns) ← decodeValues cfg.tableSize ns
    let (y, ns) ← decodeValue ns
    some (⟨e, v, y⟩, ns)

instance [TextState σ] : TextState (IndependentBits.State w σ) where
  encode s := TextState.encode s.base
  decode ns := (TextState.decode ns).map fun (e, ns) => (⟨e⟩, ns)

end Random.Cpp
