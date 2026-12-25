import Random.Engine.ChaCha
import Random.Engine.LaggedFibonacci
import Random.Engine.LinearCongruential.Rand48
import Random.Engine.SFC
import Random.Engine.SplitMix

open Random

/-- The natural number values of the first `n` outputs of an engine. -/
private def take [Engine σ α] (s : σ) : Nat → List Nat
  | 0 => []
  | n+1 => let (x, s) := Engine.next s; Engine.toNat σ x :: take s n

/-! ChaCha: the key stream of the zero key (from Bernstein's test vectors), and outputs of Rust's
`rand_chacha` 0.10 with the key `0, 1, …, 31` (as bytes) on stream `7`. -/

/-- The key `0, 1, …, 31`, as little endian words. -/
private def key : Vector UInt32 8 :=
  .ofFn fun i => (4 * i.val + (4 * i.val + 1) * 2 ^ 8 + (4 * i.val + 2) * 2 ^ 16 +
    (4 * i.val + 3) * 2 ^ 24).toUInt32

#guard take (ChaCha.ofKey (rounds := 20) (.replicate 8 0)) 4 ==
  [0xade0b876, 0x903df1a0, 0xe56a5d40, 0x28bd8653]
#guard take (ChaCha.ofKey (rounds := 8) key 7) 20 == [4080252974, 4039232948, 301709264,
  673497177, 3282634341, 1445808823, 3073773848, 1545199022, 2251045704, 97621551, 2057158591,
  1181138958, 3365188603, 325869992, 745433767, 279408345, 1978527491, 2862799440, 80147956,
  646035909]
#guard take (ChaCha.ofKey (rounds := 12) key 7) 20 == [2443286587, 2973246547, 4249687159,
  2397457597, 2713262877, 3347488754, 4148886819, 980569451, 2605561572, 3725953090, 277588031,
  3661621713, 1671902981, 2614004038, 3289760067, 854365014, 3118269191, 1009741052, 3767542989,
  766898313]
#guard take (ChaCha.ofKey (rounds := 20) key 7) 20 == [1061424968, 850975721, 443877974,
  4154126927, 2677636884, 3063576283, 1944842337, 3370609843, 3925746925, 1588993608, 4149038010,
  553716728, 388108768, 1428201, 550259703, 2006214005, 1216614385, 2306533410, 860763746,
  2584774908]
#guard
  let s := (ChaCha.ofKey (rounds := 20) key).setWordPos 1000003
  let (x, s) := s.next
  x == 643615104 && s.wordPos == 1000004

/-! SplitMix64, as Vigna's `splitmix64.c` from `1234567`. -/

#guard take ({ state := 1234567 } : SplitMix64) 5 == [6457827717110365317, 3203168211198807973,
  9817491932198370423, 4593380528125082431, 16408922859458223821]

/-! SFC64, as NumPy's `SFC64` from the words `1, 2, 3` and the counter `1`, after twelve steps. -/

#guard take (SFC64.init 1 2 3) 1 == [4895842857741926726]

/-! The lagged Fibonacci generator of glibc's `random()`: `srandom(1)` and `srandom(42)` fill the
state with the "minimal standard" generator (with signed arithmetic) and discard 310 outputs, and
`random()` drops the low bit. -/

section
open LaggedFibonacci

/-- glibc's `srandom(seed)`. -/
private def srandom (seed : Nat) : State glibc_random := Id.run do
  let mut v : Array Int := #[if seed = 0 then 1 else seed]
  for i in [1:31] do
    let w := v[i - 1]!
    let w := 16807 * (w.tmod 127773) - 2836 * (w.tdiv 127773)
    v := v.push (if w < 0 then w + 2147483647 else w)
  let s : State glibc_random := ⟨.ofFn fun i => .ofInt 32 v[i]!, ⟨3, by decide⟩⟩
  return s.update 310

#guard (take (srandom 1) 5).map (· / 2) ==
  [1804289383, 846930886, 1681692777, 1714636915, 1957747793]
#guard (take (srandom 42) 5).map (· / 2) == [71876166, 708592740, 1483128881, 907283241, 442951012]

end

/-! The 48-bit generator of `drand48`: `srand48(42)` sets the state `42 * 2 ^ 16 + 0x330E`, and
`lrand48()` is the high 31 bits of the new state. -/

section
open LinearCongruential

#guard (take (rand48.init (42 * 2 ^ 16 + 0x330E)) 5).map (· / 2 ^ 17) ==
  [1598855263, 735945821, 238553827, 906966006, 174184913]
#guard (take (Rand48.init (42 * 2 ^ 16 + 0x330E)) 5).map (· / 2 ^ 17) ==
  [1598855263, 735945821, 238553827, 906966006, 174184913]

end
