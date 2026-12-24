import Random

open Random

/-- The natural number values of the first `n` outputs of an engine. -/
private def take [Engine σ α] (s : σ) : Nat → List Nat
  | 0 => []
  | n+1 => let (x, s) := Engine.next s; Engine.toNat σ x :: take s n

/-! The C++ standard specifies the 10000th output of each predefined engine when default
constructed. -/

section
open LinearCongruential SubtractWithCarry DiscardBlock ShuffleOrder

#guard (minstd_rand0.init.update 9999).next.1 == 1043618065
#guard (minstd_rand.init.update 9999).next.1 == 399268537
#guard (ranlux24_base.init.update 9999).next.1 == 7937952
#guard (ranlux48_base.init.update 9999).next.1 == 61839128582725
#guard (ranlux24.init.update 9999).next.1 == 9901578
#guard (ranlux48.init.update 9999).next.1 == 249142670248501
#guard (knuth_b.init.update 9999).next.1 == 1112339016

#guard ((MinStd.init : MinStdRand0).update 9999).next.1 == 1043618065
#guard ((MinStd.init : MinStdRand).update 9999).next.1 == 399268537
#guard (Ranlux24Base.init.update 9999).next.1 == 7937952
#guard (Ranlux48Base.init.update 9999).next.1 == 61839128582725
#guard (Ranlux24.init.update 9999).next.1 == 9901578
#guard (Ranlux48.init.update 9999).next.1 == 249142670248501
#guard (KnuthB.init.update 9999).next.1 == 1112339016

end

/-! Outputs of the GNU libstdc++ implementation, with other seeds. -/

section
open LinearCongruential SubtractWithCarry DiscardBlock ShuffleOrder

#guard take (minstd_rand0.init 42) 3 == [705894, 1126542223, 1579310009]
#guard take (MinStd.init 42 : MinStdRand0) 3 == [705894, 1126542223, 1579310009]
#guard take (minstd_rand.init 0) 3 == [48271, 182605794, 1291394886]
#guard take (MinStd.init 0 : MinStdRand) 3 == [48271, 182605794, 1291394886]
#guard take (minstd_rand.init 2147483647) 1 == [48271]
#guard take (MinStd.init 2147483647 : MinStdRand) 1 == [48271]

#guard take (ranlux24_base.init 42) 3 == [3513247, 6126184, 2057025]
#guard take (Ranlux24Base.init 42) 3 == [3513247, 6126184, 2057025]
#guard take (ranlux48_base.init 42) 3 == [134589212629919, 261009543488320, 160567905625071]
#guard take (Ranlux48Base.init 42) 3 == [134589212629919, 261009543488320, 160567905625071]

/-- The first 25 outputs of `std::ranlux24` with seed 42: the last two come from the second
block. -/
private def ranlux24_42 : List Nat :=
  [3513247, 6126184, 2057025, 912739, 16393200, 2789896, 15965470, 600506, 1907876, 4570184,
    10332584, 9569812, 3998887, 5660594, 11199364, 9471789, 4838024, 13062501, 433593, 16150308,
    5564275, 15345508, 5521090, 5650139, 13646190]

#guard take (ranlux24.init 42) 25 == ranlux24_42
#guard take (Ranlux24.init 42) 25 == ranlux24_42

/-- The first 12 outputs of `std::ranlux48` with seed 42: the last one comes from the second
block. -/
private def ranlux48_42 : List Nat :=
  [134589212629919, 261009543488320, 160567905625071, 45883839454493, 207016888704164,
    6688834693544, 105221434705063, 148630072386436, 89498432688776, 122198631554489,
    43314784298868, 174370250222716]

#guard take (ranlux48.init 42) 12 == ranlux48_42
#guard take (Ranlux48.init 42) 12 == ranlux48_42

#guard take (knuth_b.init 42) 3 == [1095041257, 544618625, 942678115]
#guard take (KnuthB.init 42) 3 == [1095041257, 544618625, 942678115]

/-- A 64-bit subtract-with-carry generator. -/
private def swc64 : SubtractWithCarry.Config where
  wordSize := 64
  shortLag := 5
  longLag := 12
  zero_lt_shortLag := by decide
  shortLag_lt_longLag := by decide

#guard ((swc64.init 7).update 1000).next.1 == 1141342102216756268

end

/-! Independent bits and shuffle order adaptors with other base engines, against libstdc++. -/

section
open LinearCongruential SubtractWithCarry MersenneTwister ShuffleOrder

#guard take (IndependentBits.ofEngine 64 minstd_rand.init) 3 ==
  [424588054300794693, 183488142127907106, 6184150906815572162]
#guard take (IndependentBits.ofEngine 64 (MinStd.init : MinStdRand)) 3 ==
  [424588054300794693, 183488142127907106, 6184150906815572162]
#guard ((IndependentBits.ofEngine 64 minstd_rand.init).update 9999).next.1 == 8632128382831434840
#guard take (IndependentBits.ofEngine 20 minstd_rand0.init) 3 == [16806, 408304, 503000]
#guard ((IndependentBits.ofEngine 20 minstd_rand0.init).update 9999).next.1 == 310266
#guard take (IndependentBits.ofEngine 32 ranlux24_base.init) 3 ==
  [2066486613, 4074641932, 167377866]
#guard ((IndependentBits.ofEngine 32 Ranlux24Base.init).update 9999).next.1 == 812740068
#guard take (IndependentBits.ofEngine 13 (MT19937.init 5489)) 3 == [7004, 7926, 6894]
#guard take (IndependentBits.ofEngine 64 (MT19937.init 5489)) 3 ==
  [15028999435905310454, 16708911996216745849, 2342493223442167775]
#guard take (IndependentBits.ofEngine 64 (mt19937.init 5489)) 3 ==
  [15028999435905310454, 16708911996216745849, 2342493223442167775]

/-- A shuffle order configuration with a table of `7` values. -/
private def shuffle7 : ShuffleOrder.Config := ⟨7, by decide⟩

#guard take (shuffle7.ofEngine (MT19937.init 5489)) 3 == [581869302, 3499211612, 4161255391]
#guard take (shuffle7.ofEngine (mt19937.init 5489)) 3 == [581869302, 3499211612, 4161255391]

end
