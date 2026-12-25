import Random.Compat.Cpp
import Random.Engine.DiscardBlock.Ranlux
import Random.Engine.ShuffleOrder.KnuthB
import Random.Seed.SeedSeq

open Random Random.Cpp Random.MersenneTwister Random.LinearCongruential Random.SubtractWithCarry
  Random.DiscardBlock Random.ShuffleOrder
open Random.Uniform (generateCanonical generateCanonical32)

/-! Sample outputs were generated with g++ 13.3 and libstdc++, as in
```cpp
std::seed_seq q{1, 2, 3};
std::mt19937 g(q);
std::uniform_int_distribution<long long> d(1, 6);
```
Floating point outputs are compared through their bits. -/

/-- The first `n` outputs of `f`, from `s`, and the final state. -/
private def take (f : α → β × α) (s : α) : Nat → List β × α
  | 0 => ([], s)
  | n+1 => let (x, s) := f s; let (xs, s) := take f s n; (x :: xs, s)

/-- The first `n` outputs of an engine, as natural numbers. -/
private def outputs [Engine σ α] (s : σ) (n : Nat) : List Nat :=
  (take (fun s => let (x, s) := Engine.next s; (Engine.toNat σ x, s)) s n).1

/-! `std::seed_seq::generate`. -/

#guard ((SeedSeq.mk #[1, 2, 3]).generate 10).toList == [4069278582, 1003217515, 3259405872,
  538510628, 148169650, 2686142965, 4168267496, 2286043007, 1924303767, 770742192]
#guard ((SeedSeq.mk #[]).generate 5).toList ==
  [505382999, 163489202, 3932644188, 763126080, 73937346]
#guard
  let v := (SeedSeq.mk #[42, 4294967295, 7, 100, 5, 6, 7, 8]).generate 700
  [0, 1, 2, 100, 623, 699].map (v[·]!) ==
    [680887414, 2043009686, 2514003383, 494264746, 1044031370, 3838390777]

/-! Engines seeded from a `std::seed_seq`. -/

private def q : SeedSeq := ⟨#[1, 2, 3]⟩

#guard outputs (MT19937.ofSeedSeq q) 3 ==
  [1710881851, 703781052, 629188492]
#guard outputs (MT19937_64.ofSeedSeq q) 2 ==
  [1831209241179374162, 4398843623863442686]
#guard outputs (MinStd.ofSeedSeq q : MinStdRand0) 2 ==
  [811880761, 168857089]
#guard outputs (MinStd.ofSeedSeq q : MinStdRand) 2 ==
  [504372291, 532752822]
#guard outputs (Ranlux24Base.ofSeedSeq q) 2 ==
  [8501084, 11119812]
#guard outputs (Ranlux48Base.ofSeedSeq q) 2 ==
  [189958711261020, 251548599171380]
#guard outputs (Ranlux24.ofSeedSeq q) 2 ==
  [8501084, 11119812]
#guard outputs (Ranlux48.ofSeedSeq q) 2 ==
  [189958711261020, 251548599171380]
#guard outputs (KnuthB.ofSeedSeq q) 2 ==
  [1583489725, 1923838908]

/-- A run of `generate_canonical`, `uniform_int_distribution`, `uniform_real_distribution`,
`exponential_distribution`, `bernoulli_distribution`, `normal_distribution` and `std::shuffle`, with
floats as bits and booleans as `0` or `1`. -/
private def run [Engine σ α] (g : σ) : List (List Int) := Id.run do
  let (xs, g) := take generateCanonical g 4
  let (y, g) := generateCanonical32 g
  let mut out : List (List Int) :=
    [xs.map (·.toBits.toNat : Float → Int) ++ [(y.toBits.toNat : Int)]]
  let mut g := g
  let mut o : Array Int := #[]
  for (a, c) in [((1 : Int), (6 : Int)), (-5, 5), (0, 1000000), (0, 2^40), (-2^62, 2^62),
      (0, 2^32 - 1), (0, 2^32), (-2^63, 2^63 - 1), (7, 7), (-3, 3)] do
    let (x, g') := uniformInt g a c; g := g'; o := o.push x
  out := out ++ [o.toList]
  let (a, g') := take (uniformReal · (-3.0) 8.5) g 3; g := g'
  let (b, g') := take (exponential · 2.5) g 3; g := g'
  let (c, g') := take (bernoulli · 0.3) g 5; g := g'
  out := out ++ [(a ++ b).map (·.toBits.toNat : Float → Int), c.map (if · then 1 else 0)]
  let mut d : NormalDistribution := {}
  o := #[]
  for _ in [0:7] do
    let (x, d', g') := d.sample g 2.0 3.0; g := g'; d := d'; o := o.push (x.toBits.toNat : Int)
  out := out ++ [o.toList]
  for n in [20, 21, 1, 2] do
    let (x, g') := shuffle g (Array.range n); g := g'
    out := out ++ [x.toList.map Int.ofNat]
  return out ++ [(outputs g 1).map Int.ofNat]

/-! Distributions, from `std::mt19937`, `std::mt19937_64`, `std::minstd_rand`, `std::ranlux24` and
`std::knuth_b`. Those engines exercise every branch of `uniform_int_distribution`: Lemire's method
for 32 and 64-bit engines, downscaling for others and upscaling for ranges wider than the engine.
`std::shuffle` draws two positions at a time when the engine's range allows it. -/

#guard run (MT19937.init 5489) == [
    [4594049093779081438, 4605696308294777919, 4606902004611289159, 4597131610959440256,
      1059185228],
    [2, -4, 547221, 305751772442, 4546027620535315175, 4279768804, 3117454609, 8680904559048655159,
      7, -3],
    [4618642072769156042, 4601162703433433512, 13837185983428620875, 4587038388450745778,
      4601028657914388840, 4605767461149186718],
    [0, 0, 0, 1, 0],
    [4618956959320650184, 4593611961459681280, 13841450202624094171, 13825821048860288000,
      4600528952504580056, 13827547146129717688, 4592816345302986560],
    [8, 6, 18, 2, 1, 15, 5, 19, 9, 13, 12, 16, 14, 7, 17, 0, 11, 10, 3, 4],
    [16, 2, 15, 10, 20, 5, 17, 11, 8, 4, 7, 3, 12, 1, 0, 14, 18, 13, 9, 6, 19],
    [0],
    [0, 1],
    [219972873]]

#guard run (MT19937_64.init 5489) == [
    [4605262272663576278, 4598183872593850884, 4604576376909298827, 4606702045056579362,
      1016979031],
    [3, -3, 22712, 572453200177, -2082677955528228888, 2409614522, 601464886, 809001653344390859, 7,
      2],
    [4613369025182517772, 4610887779157248072, 4617945150440018682, 4592924340198543171,
      4592547103046023918, 4594727377727367358],
    [0, 1, 1, 1, 0],
    [4610621345562933827, 13825572117582837768, 4616746639082811621, 13819234347498153936,
      4615618068530401124, 4612418487279822539, 13838663474438596460],
    [14, 10, 16, 6, 7, 1, 8, 15, 3, 0, 17, 13, 19, 12, 11, 2, 9, 5, 18, 4],
    [4, 16, 9, 11, 2, 20, 3, 8, 1, 5, 15, 18, 13, 17, 19, 10, 6, 0, 7, 14, 12],
    [0],
    [0, 1],
    [1288265801825883165]]

#guard run ((MinStd.init 1 : MinStdRand)) == [
    [4590791654332896689, 4606206139977735394, 4596002314578881270, 4600841501632089754,
      1049009059],
    [5, -5, 560516, 641688657656, 2359857612829618728, 4079140225, 4083513782, -294024530682877489,
      7, 0],
    [4618534329513784108, 4614521343384688684, 13834712431091324190, 4597326249590759054,
      4604890490594960054, 4603515152468999734],
    [1, 0, 1, 0, 0],
    [4603373757426636766, 13829612638329135276, 4611165964170058377, 4600161972753785536,
      4603080239070799868, 4613002961829745939, 13832230841548107608],
    [7, 1, 16, 5, 18, 8, 9, 12, 14, 6, 17, 0, 10, 15, 3, 13, 19, 4, 11, 2],
    [0, 15, 7, 12, 2, 13, 3, 6, 14, 16, 10, 17, 19, 20, 4, 9, 8, 1, 11, 18, 5],
    [0],
    [1, 0],
    [324855843]]

#guard run (Ranlux24.init 0) == [
    [4605843608223001277, 4602783793544249134, 4602816221445809065, 4600901268795357216,
      1057019170],
    [1, -3, 28104, 333267134942, 807388097123988468, 3676946205, 3874467545, 3845348461918806485, 7,
      -3],
    [13836171236658429693, 13835365728388254595, 4618387997492612278, 4599382252543545370,
      4583462960704948808, 4595985622171236004],
    [0, 0, 0, 0, 0],
    [13835182296847199218, 4612209254451980109, 13826028006352680960, 4611413675408367861,
      13824041682223923112, 4617744887751782461, 4607728077975056368],
    [4, 1, 18, 11, 13, 15, 7, 8, 6, 19, 14, 17, 9, 10, 5, 3, 12, 0, 16, 2],
    [7, 9, 6, 17, 14, 12, 4, 15, 13, 2, 11, 16, 1, 10, 19, 3, 0, 18, 20, 8, 5],
    [0],
    [1, 0],
    [10612823]]

#guard run (KnuthB.init 1) == [
    [4600578622240800803, 4606711920992095446, 4593867157627631494, 4605659889990985403,
      1054952639],
    [4, 5, 365240, 566188484262, 2298833782022144279, 2829394607, 563613511, -4932491070547634840,
      7, 3],
    [4618782411014699788, 4620636738250770046, 4614344033981575742, 4603263461306948319,
      4596870747904829013, 4588977277775148062],
    [0, 0, 0, 0, 1],
    [13836900352925657624, 4608485160640416024, 4614822226389374876, 13817663505507214928,
      4609498770519090456, 13833600557338789790, 4616612457057477554],
    [13, 15, 12, 11, 5, 0, 8, 4, 10, 3, 9, 17, 6, 2, 16, 7, 19, 14, 1, 18],
    [10, 20, 4, 16, 1, 19, 15, 17, 9, 18, 5, 8, 0, 6, 12, 14, 11, 13, 7, 3, 2],
    [0],
    [1, 0],
    [2014119113]]
