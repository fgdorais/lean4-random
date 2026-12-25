import Random.Engine.LinearCongruential.MinStd
import Random.Engine.LinearCongruential.Rand48
import Random.Engine.MersenneTwister.MT19937
import Random.Seed.InitByArray
import Random.Seed.SplitMix
import Random.Uniform.Bits
import Random.Uniform.Float
import Random.Uniform.Int

open Random Uniform

/-- `n` draws from `f`. -/
private def draws (f : σ → α × σ) (s : σ) : Nat → List α
  | 0 => []
  | n + 1 => let (x, s) := f s; x :: draws f s n

/-! Integers below `1000`. -/

section
open MersenneTwister LinearCongruential

/-- The words of an engine as numbers. -/
private def word [Engine σ α] : σ → Nat × σ := Uniform.nextNat

/-- Libstdc++'s `uniform_int_distribution<uint64_t>(0, m)`, as g++ 13. -/
private def cppUniform [Engine σ α] (s : σ) (m : Nat) : Nat × σ :=
  let r := Engine.range σ
  if m + 1 < r then
    if r = 2 ^ 32 then lemire word 32 (m + 1) s
    else if r = 2 ^ 64 then lemire word 64 (m + 1) s
    else division word (r - 1) (m + 1) s
  else combine (lemire word 32 (m / r + 1)) word r m 64 s

-- Lemire's method with 32-bit and 64-bit words.
#guard draws (cppUniform · 999) MT19937.init 5 == [814, 135, 905, 835, 126]
#guard draws (cppUniform · 999) MT19937_64.init 5 == [786, 250, 710, 946, 19]
-- Division and combining, with `minstd_rand`.
#guard draws (cppUniform · 999) (MinStd.init : MinStdRand) 5 == [0, 85, 601, 891, 967]

-- Rejection, as Python's `random.seed(42)` and `randrange(1000)`.
#guard draws (rejection (fun k s => let (x, s) := s.next; ((x >>> (32 - k).toUInt32).toNat, s))
  10 1000) (MT19937.initByArray #[42]) 5 == [654, 114, 25, 759, 281]

-- The modulo method, as Java's `new Random(42).nextInt(1000)`.
#guard draws (modulo (fun s => let (x, s) := Rand48.next s; ((x >>> 17).toNat, s)) 31 1000)
  (Rand48.init (42 ^^^ 0x5DEECE66D)) 5 == [130, 763, 248, 884, 970]

-- Canon's method and Lemire's method, as Rust's `SmallRng::seed_from_u64(42)` with
-- `random_range(0..1000)` and `Uniform::new(0, 1000)`, for `u64` and `u32`.
#guard draws (canon (fun s => let (x, s) := Xoshiro.Xoshiro256PP.next s; (x.toNat, s)) 64 1000)
  (Xoshiro.Xoshiro256PP.ofSplitMix 42) 5 == [814, 318, 983, 701, 793]
#guard draws (canon (fun s => let (x, s) := Xoshiro.Xoshiro256PP.next s; ((x >>> 32).toNat, s))
  32 1000) (Xoshiro.Xoshiro256PP.ofSplitMix 42) 5 == [814, 318, 983, 701, 793]
#guard draws (lemire (fun s => let (x, s) := Xoshiro.Xoshiro256PP.next s; (x.toNat, s)) 64 1000)
  (Xoshiro.Xoshiro256PP.ofSplitMix 42) 5 == [814, 318, 983, 701, 793]

end

/-! Combining draws beyond an engine's range, as `uniform_int_distribution<uint64_t>(0, 2 ^ 40)`
with `minstd_rand` in g++ 13. -/

/-- Libstdc++'s `uniform_int_distribution<uint64_t>(0, m)` for engines with ranges not powers of
two, as g++ 13. -/
private def cppUniformDiv [Engine σ α] (s : σ) (m : Nat) : Nat × σ :=
  let r := Engine.range σ
  if m + 1 < r then division Uniform.nextNat (r - 1) (m + 1) s
  else if _ : 1 < r ∧ r ≤ m then
    combine (cppUniformDiv · (m / r)) Uniform.nextNat r m 64 s
  else Uniform.nextNat s
termination_by m
decreasing_by exact Nat.div_lt_self (by lia) (by lia)

/-- `minstd_rand` with its default seed. -/
private def minstd : LinearCongruential.MinStdRand := LinearCongruential.MinStd.init

#guard draws (cppUniformDiv · (2 ^ 40)) minstd 5 ==
  [182605793, 663339683604, 1065559244098, 567790399048, 289359489394]

/-! Floating point numbers. -/

-- `std::generate_canonical<double, 53>`, as g++ 13.
#guard (draws generateCanonical MersenneTwister.MT19937.init 2).map Float.toBits ==
  [0x3fc1574f7b6848de, 0x3feab863ef3cfc3f]
#guard (draws generateCanonical minstd 2).map Float.toBits ==
  [0x3fb5c4afc25715b1, 0x3fec88145f989ce2]

-- Python's `random.seed(42)` and `random()`.
#guard
  let s := MersenneTwister.MT19937.initByArray #[42]
  let f (s : MersenneTwister.MT19937) :=
    let (a, s) := s.next
    let (b, s) := s.next
    (dyadic ((a >>> 5).toNat * 2 ^ 26 + (b >>> 6).toNat) 53, s)
  (draws f s 2).map Float.toBits == [0x3fe4762f307200c5, 0x3f999c6b5eeb2060]

-- Rust's `random::<f64>()`, `random::<f32>()`, `Open01`, `OpenClosed01` and
-- `random_range(0.0..1.0)`, with `SmallRng::seed_from_u64(42)`.
#guard
  let s := Xoshiro.Xoshiro256PP.ofSplitMix 42
  let (a, s) := s.next
  let (b, s) := s.next
  let (c, s) := s.next
  let (d, s) := s.next
  let (e, _) := s.next
  [(float53 a).toBits, (float24 (b >>> 32).toUInt32).toBits.toUInt64, (open01 c).toBits,
    (openClosed01 d).toBits, (float52 e).toBits] ==
  [0x3fea0ec9a9e88ecd, 0x3ea33c82, 0x3fef7c0f9f61849d, 0x3fe66fb3ec019b07, 0x3fe96463870e908c]

/-! Bits from words. -/

/-- The 32-bit words of `MT19937` as numbers. -/
private def mtWord (s : MersenneTwister.MT19937) : Nat × MersenneTwister.MT19937 :=
  let (x, s) := s.next; (x.toNat, s)

-- Python's `random.seed(42)` and `getrandbits(k)` for `k = 5, 32, 70`.
#guard
  let s := MersenneTwister.MT19937.initByArray #[42]
  let (a, s) := highBits mtWord 32 5 s
  let (b, s) := lowFirst mtWord 32 32 s
  let (c, _) := lowFirst mtWord 32 70 s
  [a, b, c] == [20, 478163327, 327273841618135227089]

-- NumPy's `RandomState(42).randint(0, 2 ** 64, dtype=np.uint64)`: two 32-bit words, the first
-- one highest.
#guard
  let s := MersenneTwister.MT19937.init 42
  let (a, s) := highFirst mtWord 32 64 s
  let (b, _) := highFirst mtWord 32 64 s
  [a, b] == [6909045637428952499, 17537583593393853710]
