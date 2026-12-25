/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.DiscardBlock
public import Random.Engine.SubtractWithCarry.RanluxBase

public section

/-! # RANLUX generators on fixed-width words

The RANLUX24 and RANLUX48 generators, as for `std::ranlux24` and `std::ranlux48`, with the fast
base generators `Ranlux24Base` and `Ranlux48Base` from `Random.Engine.SubtractWithCarry.RanluxBase`.
Their outputs agree with the generic `ranlux24.init` and `ranlux48.init`: `toState` is a map of
engines and commutes with `init`.

Sample usage:
```
import Random.Engine.DiscardBlock.Ranlux

open Random.DiscardBlock

#eval (Ranlux24.init.update 9999).next.1 -- 9901578
#eval (Ranlux48.init.update 9999).next.1 -- 249142670248501
```
-/

namespace Random.DiscardBlock

open SubtractWithCarry

/-- State of the RANLUX24 generator on `UInt32` words, as for `std::ranlux24`. -/
abbrev Ranlux24 := State ranlux24 Ranlux24Base

/-- State of the RANLUX48 generator on `UInt64` words, as for `std::ranlux48`. -/
abbrev Ranlux48 := State ranlux48 Ranlux48Base

/-- RANLUX24 initialization given an optional seed, as for `std::ranlux24`; a seed of `0` stands
for the default seed `19780503`. -/
def Ranlux24.init (seed : UInt32 := 0) : Ranlux24 := ranlux24.ofEngine (Ranlux24Base.init seed)

/-- RANLUX48 initialization given an optional seed, as for `std::ranlux48`; a seed of `0` stands
for the default seed `19780503`. -/
def Ranlux48.init (seed : UInt64 := 0) : Ranlux48 := ranlux48.ofEngine (Ranlux48Base.init seed)

/-- Conversion to a generic RANLUX24 state, as a map of engines. -/
def Ranlux24.toStateHom :
    Engine.Hom Ranlux24 (State ranlux24 (SubtractWithCarry.State ranlux24_base)) :=
  State.map Ranlux24Base.toStateHom

/-- Conversion to a generic RANLUX48 state, as a map of engines. -/
def Ranlux48.toStateHom :
    Engine.Hom Ranlux48 (State ranlux48 (SubtractWithCarry.State ranlux48_base)) :=
  State.map Ranlux48Base.toStateHom

theorem Ranlux24.toState_init (seed : UInt32) :
    Ranlux24.toStateHom.state (Ranlux24.init seed) = ranlux24.init seed.toNat := by
  simp [Ranlux24.toStateHom, Ranlux24.init, ranlux24.init, State.map, Config.ofEngine,
    Ranlux24Base.toStateHom, Ranlux24Base.toState_init]

theorem Ranlux48.toState_init (seed : UInt64) :
    Ranlux48.toStateHom.state (Ranlux48.init seed) = ranlux48.init seed.toNat := by
  simp [Ranlux48.toStateHom, Ranlux48.init, ranlux48.init, State.map, Config.ofEngine,
    Ranlux48Base.toStateHom, Ranlux48Base.toState_init]

end Random.DiscardBlock
