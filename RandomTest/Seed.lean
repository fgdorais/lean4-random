import Random.Seed.InitByArray
import Random.Seed.SHA2
import Random.Seed.SeedSeq
import Random.Seed.SeedSequence
import Random.Seed.SplitMix

open Random

/-! SHA-2: the test vectors of FIPS 180-4 for `"abc"`, and longer messages as Python's `hashlib`. -/

section
open SHA2

/-- The first and last bytes of a digest. -/
private def ends (b : ByteArray) : List Nat := [b[0]!.toNat, b[1]!.toNat, b[b.size - 1]!.toNat]

#guard ends (sha256 "abc".toUTF8) == [0xba, 0x78, 0xad]
#guard ends (sha512 "abc".toUTF8) == [0xdd, 0xaf, 0x9f]
#guard ends (sha256 (.mk (.replicate 200 97))) == [0xc2, 0xa9, 0xe5]
#guard ends (sha512 (.mk (.replicate 200 97))) == [0x4b, 0x11, 0x9f]
#guard (sha256 .empty).size == 32 && ends (sha256 .empty) == [0xe3, 0xb0, 0x55]

end

/-! `SeedSequence`, as NumPy 2.5's `numpy.random.SeedSequence`. -/

#guard (SeedSequence.ofNat 42).generateState 6 == #[3444837047, 2669555309, 2046530742, 3581440988,
  1691623607, 2099784219]
#guard (SeedSequence.ofNat 42).generateState64 3 ==
  #[11465652750463011511, 15382171918060459190, 9018504550953525431]
#guard (SeedSequence.ofNat (2 ^ 100 + 7)).generateState 6 == #[1523537530, 7724331, 1975607920,
  2869613165, 2234359096, 4020345359]
#guard (SeedSequence.ofNat 0).generateState 6 == #[2968811710, 3677149159, 745650761, 2884920346,
  2642120001, 549907821]
#guard
  let (c, _) := (SeedSequence.ofNat 42).spawn 2
  c[0]!.generateState 4 ++ c[1]!.generateState 4 ==
    #[2684470948, 3757501821, 1691896351, 1126406280, 4091952314, 31242083, 366899054, 1794014678]
#guard (SeedSequence.ofList [1, 2, 2 ^ 40]).generateState 5 == #[3165178147, 1546745188,
  2572316823, 646107796, 2324312865]
#guard (SeedSequence.ofNat 7 [3, 5]).generateState 5 == #[1656696003, 697581470, 874558966,
  753872752, 1843506285]
#guard (SeedSequence.ofNat 7 (poolSize := 8)).generateState 9 ==
  #[4073991759, 3860319326, 1691695900, 522132654, 3069485573, 2982616557, 3936096425, 3846322761,
    1529687222]

/-! `std::seed_seq`, as g++ 13.3's libstdc++, and the engines seeded from it. -/

section
open MersenneTwister LinearCongruential SubtractWithCarry DiscardBlock ShuffleOrder

/-- The natural number values of the first `n` outputs of an engine. -/
private def take [Engine σ α] (s : σ) : Nat → List Nat
  | 0 => []
  | n+1 => let (x, s) := Engine.next s; Engine.toNat σ x :: take s n

private def q : SeedSeq := ⟨#[1, 2, 3]⟩

#guard (q.generate 10).toList == [4069278582, 1003217515, 3259405872, 538510628, 148169650,
  2686142965, 4168267496, 2286043007, 1924303767, 770742192]
#guard ((SeedSeq.mk #[]).generate 5).toList ==
  [505382999, 163489202, 3932644188, 763126080, 73937346]
#guard
  let v := (SeedSeq.mk #[42, 4294967295, 7, 100, 5, 6, 7, 8]).generate 700
  [0, 1, 2, 100, 623, 699].map (v[·]!) ==
    [680887414, 2043009686, 2514003383, 494264746, 1044031370, 3838390777]

#guard take (MT19937.ofSeedSeq q) 3 == [1710881851, 703781052, 629188492]
#guard take (MT19937_64.ofSeedSeq q) 2 == [1831209241179374162, 4398843623863442686]
#guard take (MinStd.ofSeedSeq q : MinStdRand0) 2 == [811880761, 168857089]
#guard take (MinStd.ofSeedSeq q : MinStdRand) 2 == [504372291, 532752822]
#guard take (Ranlux24Base.ofSeedSeq q) 2 == [8501084, 11119812]
#guard take (Ranlux48Base.ofSeedSeq q) 2 == [189958711261020, 251548599171380]
#guard take (Ranlux24.ofSeedSeq q) 2 == [8501084, 11119812]
#guard take (Ranlux48.ofSeedSeq q) 2 == [189958711261020, 251548599171380]
#guard take (KnuthB.ofSeedSeq q) 2 == [1583489725, 1923838908]

end

/-! SplitMix64 seeding, as Rust's `seed_from_u64` of `rand` 0.10. -/

section
open Xoshiro

#guard (Xoshiro256PP.ofSplitMix 0).next.1 == 5987356902031041503
#guard (Xoshiro256PP.ofSplitMix 12345).next.1 == 10201931350592234856
#guard (Xoshiro128PP.ofSplitMix 0).next.1 == 1179900579

end
