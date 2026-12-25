/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine.ShuffleOrder
public import Random.Engine.LinearCongruential.MinStd

public section

/-! # Knuth B generator on fixed-width words

The Knuth B generator, as for `std::knuth_b`, with the fast base generator `MinStdRand0` from
`Random.Engine.LinearCongruential.MinStd`. Its outputs agree with the generic `knuth_b.init`: `toState`
is a map of engines and commutes with `init`.

Sample usage:
```
import Random.Engine.ShuffleOrder.KnuthB

open Random.ShuffleOrder

#eval (KnuthB.init.update 9999).next.1 -- 1112339016
```
-/

namespace Random.ShuffleOrder

open LinearCongruential

/-- State of the Knuth B generator, as for `std::knuth_b`. -/
abbrev KnuthB := State knuth_b MinStdRand0

/-- Knuth B initialization given an optional seed, as for `std::knuth_b`. -/
def KnuthB.init (seed : UInt32 := 1) : KnuthB := knuth_b.ofEngine (MinStd.init seed)

/-- Conversion to a generic Knuth B state, as a map of engines. -/
def KnuthB.toStateHom :
    Engine.Hom KnuthB (State knuth_b (LinearCongruential.State minstd_rand0)) :=
  State.map (MinStd.toStateHom : Engine.Hom MinStdRand0 (LinearCongruential.State minstd_rand0))
    (fun _ => rfl) rfl rfl

theorem KnuthB.toState_init (seed : UInt32) :
    KnuthB.toStateHom.state (KnuthB.init seed) = knuth_b.init seed.toNat := by
  exact (State.map_ofEngine _ _ _ _ _).trans
    (congrArg knuth_b.ofEngine (MinStd.toState_init (a := 16807) seed))

end Random.ShuffleOrder
