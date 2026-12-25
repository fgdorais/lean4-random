/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine

public section

/-! # PCG generators

Generic implementation of O'Neill's PCG generators: a linear congruential generator modulo
`2 ^ b`, with an odd increment that selects one of `2 ^ (b - 1)` streams (or no increment, for the
multiplicative variants), and an output function that permutes the state into a shorter word. The
output functions are `XSH RR`, `XSL RR` and `DXSM`.

The configurations `pcg32` (`pcg_setseq_64_xsh_rr_32`), `pcg64` (`pcg_setseq_128_xsl_rr_64`),
`pcg64_mcg` (`pcg_mcg_128_xsl_rr_64`) and `pcg64_dxsm` (`pcg_cm_setseq_128_dxsm_64`, with its
64-bit "cheap multiplier") agree with the reference implementation `pcg_variants.h`. As there, the
64-bit state generators and `DXSM` compute their output from the state before the step, and the
128-bit `XSL RR` generators from the state after the step.

`State.seed` is the reference seeding `srandom(initstate, initseq)`, and `State.advance` jumps
ahead by any number of steps in `O(log n)` operations.

PCG64 is the default generator of NumPy, and Rust's `rand_pcg` provides all four.
`Random.Engine.PCG.Fast` has fast versions on machine words.

Sample usage:
```
import Random.Engine.PCG

open Random.PCG

#eval (State.seed (cfg := pcg32) 42 54).next.1.toNat -- 2707161783
```

### References:

- O'Neill, Melissa E. (2014), [**PCG: A family of simple fast space-efficient statistically good
  algorithms for random number generation**](https://www.pcg-random.org/paper.html),
  Technical report HMC-CS-2014-0905, Harvey Mudd College.

- O'Neill, Melissa E., [**PCG, a family of better random number generators**](
  https://www.pcg-random.org/).
-/

namespace Random.PCG

/-- The output functions of PCG generators, from `b`-bit states to `w`-bit outputs. -/
inductive Output where
  /-- `XSH RR`: an xorshift high, then a random rotation. -/
  | xshRR
  /-- `XSL RR`: the xor of the two halves, then a random rotation, for `w = b / 2`. -/
  | xslRR
  /-- `DXSM`: double xorshift multiply, for `w = b / 2`, with the multiplier of the step. -/
  | dxsm
deriving Inhabited, BEq, Repr

/-- PCG generator configuration. -/
structure Config where
  /-- Size of states (`b`). -/
  stateSize : Nat
  /-- Size of outputs (`w`). -/
  outputSize : Nat
  /-- Multiplier of the linear congruential step. -/
  multiplier : Nat
  /-- Output function. -/
  output : Output
  /-- Whether the output is computed from the state before the step. -/
  outputPrevious : Bool

/-- PCG generator state. -/
@[ext] structure State (cfg : Config) where
  /-- Current state of the linear congruential generator. -/
  state : BitVec cfg.stateSize
  /-- Increment: odd, or zero for multiplicative generators, whose states are odd. -/
  increment : BitVec cfg.stateSize

namespace Config

/-- Rotate `x` right by `r < w` bits, as in the reference implementation:
`x >>> r ||| x <<< (w - r)`. -/
@[expose] def rotr (x r : BitVec w) : BitVec w := x >>> r ||| x <<< (BitVec.ofNat w w - r)

/-- `log₂` of the output size, the number of bits for a rotation. -/
@[expose] def rotBits (cfg : Config) : Nat := cfg.outputSize.log2

/-- The output function applied to a state. -/
@[expose] def permute (cfg : Config) (s : BitVec cfg.stateSize) : BitVec cfg.outputSize :=
  let b := cfg.stateSize
  let w := cfg.outputSize
  match cfg.output with
  | .xshRR =>
    let r := cfg.rotBits
    let x := ((s >>> ((r + w) / 2) ^^^ s) >>> (b - r - w)).setWidth w
    rotr x ((s >>> (b - r)).setWidth w)
  | .xslRR =>
    let x := (s >>> (b / 2) ^^^ s).setWidth w
    rotr x ((s >>> (b - cfg.rotBits)).setWidth w)
  | .dxsm =>
    let hi := (s >>> w).setWidth w
    let lo := s.setWidth w ||| 1
    let hi := hi ^^^ hi >>> (w / 2)
    let hi := hi * .ofNat w cfg.multiplier
    let hi := hi ^^^ hi >>> (3 * w / 4)
    hi * lo

end Config

namespace State
variable {cfg : Config}

/-- One linear congruential step. -/
@[expose] def step (s : State cfg) : State cfg :=
  { s with state := s.state * .ofNat _ cfg.multiplier + s.increment }

/-- The next output and the next state. -/
@[expose] protected def next (s : State cfg) : BitVec cfg.outputSize × State cfg :=
  if cfg.outputPrevious then (cfg.permute s.state, s.step) else
    let s := s.step
    (cfg.permute s.state, s)

/-- Update the state by a number of generation steps (default 1). -/
@[expose] protected def update (s : State cfg) : (steps : Nat := 1) → State cfg
  | 0 => s
  | steps+1 => s.step.update steps

/-- `srandom(initstate, initseq)`: the increment `2 * initseq + 1` and the state `initstate`,
with a step before and after adding `initstate`. -/
@[expose] def seed (initstate initseq : Nat) : State cfg :=
  let s : State cfg := step ⟨0, .ofNat _ (2 * initseq + 1)⟩
  step { s with state := s.state + .ofNat _ initstate }

/-- `srandom(initstate)` for multiplicative generators: the state `initstate`, made odd. -/
@[expose] def seedMCG (initstate : Nat) : State cfg := ⟨.ofNat _ initstate ||| 1, 0⟩

/-- `delta` steps of `x ↦ m * x + c` modulo `2 ^ b`, by square and multiply. -/
@[expose] def advanceLCG (b m c x delta : Nat) : Nat :=
  loop 1 0 m c delta
where
  /-- The accumulated map `x ↦ am * x + ac`, the current one `x ↦ cm * x + cc`. -/
  loop (am ac cm cc : Nat) (d : Nat) : Nat :=
    if d = 0 then (am * x + ac) % 2 ^ b else
    let (am, ac) := if d % 2 = 1 then (am * cm % 2 ^ b, (ac * cm + cc) % 2 ^ b) else (am, ac)
    loop am ac (cm * cm % 2 ^ b) ((cm + 1) * cc % 2 ^ b) (d / 2)
  termination_by d
  decreasing_by lia

/-- `advance(delta)`: jump ahead by `delta` steps, in `O(log delta)` operations. -/
@[expose] def advance (s : State cfg) (delta : Nat) : State cfg :=
  { s with state := .ofNat _ <|
      advanceLCG cfg.stateSize cfg.multiplier s.increment.toNat s.state.toNat delta }

end State

instance (cfg) : Std.Stream (State cfg) (BitVec cfg.outputSize) where
  next? s := s.next

instance (cfg) : Engine (State cfg) (BitVec cfg.outputSize) where
  next := State.next
  toNat := BitVec.toNat
  min := 0
  max := .allOnes _

/-- The default 64-bit multiplier `6364136223846793005`. -/
@[expose, reducible] def mult64 : Nat := 6364136223846793005

/-- The default 128-bit multiplier `0x2360ed051fc65da44385df649fccf645`. -/
@[expose, reducible] def mult128 : Nat := 0x2360ed051fc65da44385df649fccf645

/-- The "cheap multiplier" `0xda942042e4dd58b5` of 128-bit `cm` generators. -/
@[expose, reducible] def multCheap : Nat := 0xda942042e4dd58b5

/-- Configuration of PCG32, `pcg_setseq_64_xsh_rr_32`. -/
@[expose, reducible] def pcg32 : Config where
  stateSize := 64
  outputSize := 32
  multiplier := mult64
  output := .xshRR
  outputPrevious := true

/-- Configuration of PCG64, `pcg_setseq_128_xsl_rr_64`. -/
@[expose, reducible] def pcg64 : Config where
  stateSize := 128
  outputSize := 64
  multiplier := mult128
  output := .xslRR
  outputPrevious := false

/-- Configuration of PCG64 MCG, `pcg_mcg_128_xsl_rr_64`, with increment `0`. -/
@[expose, reducible] def pcg64_mcg : Config := pcg64

/-- Configuration of PCG64 DXSM, `pcg_cm_setseq_128_dxsm_64`. -/
@[expose, reducible] def pcg64_dxsm : Config where
  stateSize := 128
  outputSize := 64
  multiplier := multCheap
  output := .dxsm
  outputPrevious := true

end Random.PCG
