import Random.Distribution.Normal
import Random.Distribution.Ziggurat.Julia
import Random.Distribution.Ziggurat.NumPy
import Random.Distribution.Ziggurat.Rust
import Random.Engine.MersenneTwister.MT19937
import Random.Engine.PCG.Fast
import Random.Engine.Xoshiro.PlusPlus
import Random.Sample.Choose
import Random.Sample.Shuffle
import Random.Seed.InitByArray
import Random.Seed.SplitMix
import Random.Uniform.Bits
import Random.Uniform.Float
import Random.Uniform.Int

open Random

/-- `n` draws from `f`. -/
private def draws (f : σ → α × σ) (s : σ) : Nat → List α
  | 0 => []
  | n + 1 => let (x, s) := f s; x :: draws f s n

/-- The sum of `n` draws from `f`, from left to right. -/
private def sumDraws (f : σ → Float × σ) (s : σ) (n : Nat) : Float :=
  (draws f s n).foldl (· + ·) 0.0

/-! Ziggurat methods. -/

section
open Xoshiro

/-- The state of Rust's `SmallRng::seed_from_u64(42)`, set as Julia's
`Xoshiro(13679457532755275413, 2949826092126892291, 5139283748462763858, 6349198060258255764)`. -/
private def xoshiro : Xoshiro256PP := Xoshiro256PP.ofSplitMix 42

#guard xoshiro.next.1 == 15021278609987233951

/-- 64-bit words. -/
private def word (s : Xoshiro256PP) : UInt64 × Xoshiro256PP := s.next

/-- Doubles in `[0, 1)` from the high 53 bits of a word. -/
private def unif (s : Xoshiro256PP) : Float × Xoshiro256PP :=
  let (x, s) := s.next; (Uniform.float53 x, s)

-- Julia's `randn` and `randexp`: the sums of 2000 deviates.
#guard (sumDraws (Ziggurat.intNormal Ziggurat.juliaNormal (fun s => let (x, s) := s.next;
  (x >>> 12, s)) unif fun r => ((r >>> 1 &&& 0xff).toNat, r &&& 1 = 1, r >>> 1)) xoshiro
  2000).toBits == 0x404270964ff3c8f5
#guard (sumDraws (Ziggurat.intExponential Ziggurat.juliaExponential (fun s => let (x, s) := s.next;
  (x >>> 12, s)) unif fun r => ((r &&& 0xff).toNat, r)) xoshiro 2000).toBits == 0x40a0159125db5c47

-- Rust's `StandardNormal` and `Exp1`: the sums of 2000 deviates.
#guard (sumDraws (Ziggurat.floatZiggurat Ziggurat.rustNormal word unif true
  (fun x => Float.exp (-x * x / 2.0))
  (Ziggurat.normalTail Ziggurat.rustNormal.r fun s => let (x, s) := s.next; (Uniform.open01 x, s)))
  xoshiro 2000).toBits == 0x403c95550e6c215a
#guard (sumDraws (Ziggurat.floatZiggurat Ziggurat.rustExponential word unif false
  (fun x => Float.exp (-x)) fun s _ =>
    let (v, s) := unif s; (Ziggurat.rustExponential.r - Float.log v, s))
  xoshiro 2000).toBits == 0x409eb7492ace508e

end

section
open PCG

/-- NumPy's `PCG64` with `state` `0x0123456789abcdef0fedcba987654321` and `inc`
`0x1111111111111111111111111111111b`. -/
private def pcg : PCG64 :=
  ⟨⟨0x0123456789abcdef, 0x0fedcba987654321⟩, ⟨0x1111111111111111, 0x111111111111111b⟩⟩

/-- Doubles in `[0, 1)` from the high 53 bits of a word. -/
private def pcgUnif (s : PCG64) : Float × PCG64 := let (x, s) := s.next; (Uniform.float53 x, s)

-- NumPy's `Generator.standard_normal` and `standard_exponential`: the first deviate and the sum
-- of 2000.
private def numpyNormal := Ziggurat.intNormal Ziggurat.numpyNormal PCG64.next pcgUnif fun r =>
  ((r &&& 0xff).toNat, r >>> 8 &&& 1 = 1, r >>> 9 &&& 0x000fffffffffffff)
private def numpyExponential := Ziggurat.intExponential Ziggurat.numpyExponential PCG64.next pcgUnif
  fun r => ((r >>> 3 &&& 0xff).toNat, r >>> 11)

#guard (numpyNormal pcg).1.toBits == 0x3f9ba4fd62330e7e
#guard (sumDraws numpyNormal pcg 2000).toBits == 0x4011aaf53af7384c
#guard (numpyExponential pcg).1.toBits == 0x3fe80068df256949
#guard (sumDraws numpyExponential pcg 2000).toBits == 0x409e16e9c641a123

/-- NumPy's 32-bit words of `PCG64`: the low half of a 64-bit word, then its high half. -/
private def next32 : PCG64 × Option UInt64 → Nat × (PCG64 × Option UInt64)
  | (s, some h) => (h.toNat, (s, none))
  | (s, none) => let (x, s) := s.next; ((x &&& 0xffffffff).toNat, (s, some (x >>> 32)))

/-- NumPy's `bounded` for bounds below `2 ^ 32`: Lemire's method with 32-bit words. -/
private def bounded (n : Nat) := Uniform.lemire next32 32 n

-- NumPy's `Generator.choice(1000, 6, replace=False)`: Floyd's algorithm, then a shuffle.
#guard
  let (x, s) := Choose.floyd bounded 1000 6 (pcg, none)
  (Shuffle.fisherYates bounded x s).1 == #[956, 93, 534, 624, 210, 233]

end

/-! Other normal deviates. -/

section
open MersenneTwister

-- Libstdc++'s `normal_distribution<double>` with `mt19937`: the polar method with
-- `generate_canonical`, closed, giving the second deviate of each pair first.
#guard
  let p (s : MT19937) := Normal.polar Uniform.generateCanonical Float.log true s
  let ((x₁, y₁), s) := p MT19937.init
  let ((x₂, y₂), _) := p s
  [y₁, x₁, y₂, x₂].map Float.toBits ==
    [0x3fc1384491bd8788, 0xbfc2bca3617854c4, 0x3fdd7b4ae70ed411, 0xbffdf130acb76077]

/-- Python's `random()`. -/
private def pyRandom (s : MT19937) : Float × MT19937 :=
  let (a, s) := s.next
  let (b, s) := s.next
  (Uniform.dyadic ((a >>> 5).toNat * 2 ^ 26 + (b >>> 6).toNat) 53, s)

-- Python's `random.seed(42)` and `gauss()`: the Box–Muller method, the cosine first.
#guard
  let ((x, y), s) := Normal.boxMuller pyRandom (MT19937.initByArray #[42])
  let ((z, _), _) := Normal.boxMuller pyRandom s
  [x, y, z].map Float.toBits == [0xbfc2718d4a9a8111, 0xbfc621b486646b7c, 0xbfbc7f3240f58c66]

-- Python's `random.seed(42)` and `normalvariate()`.
#guard (draws (Normal.ratioOfUniforms pyRandom) (MT19937.initByArray #[42]) 3).map Float.toBits ==
  [0x3fcf66da833dc5a5, 0xbfdfcc4cc31ff71e, 0x3ff4139a6995f6a2]

-- R's `qnorm`.
#guard [Normal.quantile 0.975, Normal.quantile 1e-10, Normal.quantile 0.3].map Float.toBits ==
  [0x3fff5c0331eeff82, 0xc0197203597a2154, 0xbfe0c7e39582c5fa]

/-! Shuffles and sampling. -/

/-- Python's `_randbelow`. -/
private def pyBelow (n : Nat) : MT19937 → Nat × MT19937 :=
  Uniform.rejection (fun k s => let (x, s) := s.next; ((x >>> (32 - k).toUInt32).toNat, s))
    (n.log2 + 1) n

-- Python's `random.seed(42)` and `shuffle(list(range(10)))`.
#guard (Shuffle.fisherYates pyBelow (Array.range 10) (MT19937.initByArray #[42])).1 ==
  #[7, 3, 2, 8, 5, 6, 9, 4, 0, 1]

-- Python's `random.seed(42)` and `sample(range(20), 5)` and `sample(range(100), 5)`.
#guard (Choose.pool pyBelow 20 5 (MT19937.initByArray #[42])).1 == #[3, 0, 8, 7, 16]
#guard (Choose.rejection pyBelow 100 5 (MT19937.initByArray #[42])).1 == #[81, 14, 3, 94, 35]

-- Python's `random.seed(42)` and `choices(range(4), weights=[1, 2, 3, 4], k=8)`.
#guard
  let c := Choose.cumulativeSums #[1, 2, 3, 4]
  draws (fun s => let (u, s) := pyRandom s; (Choose.bisectRight c (u * c.back!) 3, s))
    (MT19937.initByArray #[42]) 8 == [3, 0, 1, 1, 3, 3, 3, 0]

end

section
open Xoshiro

/-- Julia's `rand(rng, 1:n) - 1`: Lemire's method with 64-bit words. -/
private def jlBelow (n : Nat) : Xoshiro256PP → Nat × Xoshiro256PP :=
  Uniform.lemire (fun s => let (x, s) := s.next; (x.toNat, s)) 64 n

-- Julia's `shuffle!(rng, collect(0:9))`, `randperm(rng, 10) .- 1` and `randcycle(rng, 10) .- 1`.
#guard (Shuffle.fisherYatesUp jlBelow (Array.range 10) xoshiro).1 == #[2, 7, 9, 4, 6, 8, 5, 1, 3, 0]
#guard (Shuffle.insideOut jlBelow 10 xoshiro).1 == #[2, 7, 9, 4, 6, 8, 5, 1, 3, 0]
#guard (Shuffle.sattolo jlBelow 10 xoshiro).1 == #[7, 9, 4, 6, 8, 1, 5, 2, 3, 0]

end
