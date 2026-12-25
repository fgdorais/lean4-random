# lean4-random

Pseudorandom number generators for Lean 4.

**Not for cryptographic uses.** This library aims to reproduce the random numbers of other
languages exactly. Its generators, including ChaCha, and its hash functions have not been reviewed
for security and make no attempt to run in constant time or to protect secrets in memory.

This is a half-cell of the [Batteries Cell Network][template]: it follows the toolchains of
[Batteries](https://github.com/leanprover-community/batteries) and can be safely imported
together with Batteries and the other cells, but it doesn't require Batteries. Its only
requirement is the half-cell [lean4-scalar-arrays](https://github.com/fgdorais/lean4-scalar-arrays).

## Contents

The library is organized by algorithm, from generic to specific:

- `Random.Engine.*`: the generators, one generic implementation per family, with fast
  versions on machine words proved to agree with the generic ones.
- `Random.Seed.*`: ways of turning seeds into engine states.
- `Random.Uniform.*`: ways of turning words into integers in a range and floating point numbers.
- `Random.Distribution.*` and `Random.Sample.*`: methods for normal and exponential deviates, and
  for shuffling and sampling.
- `Random.Compat.*`: the random numbers of particular languages and libraries, as settings and
  adjustments of the generic algorithms.

The functions are pure: each takes a state and returns its result with the new state, which the
caller passes on to the next call.

Namespaces leave out the classification level: `Random.Engine.MersenneTwister` defines
`Random.MersenneTwister`, and `Random.Compat.Python` defines `Random.Python`.

### Engines

- `Random.Engine.MersenneTwister`: a generic implementation of the Mersenne Twister generator of
  Matsumoto and Nishimura, with the standard 32-bit MT19937 and 64-bit MT19937-64
  configurations, and a `Std.Stream` interface. Seeding follows the reference implementations,
  with the same default seed `5489`, so outputs agree with `std::mt19937` and `std::mt19937_64`,
  and with NumPy's legacy seeding (`RandomState(seed)` or `MT19937()._legacy_seeding(seed)`).
- `Random.Engine.MersenneTwister.MT19937`: fast implementations of MT19937 and MT19937-64 on
  `UInt32` and `UInt64` words (`MT19937` and `MT19937_64`), with their state stored unboxed in a
  `UInt32Array` or `UInt64Array`, the same outputs as the generic ones and conversions to and
  from their states. Besides `next`, they have `fold` and `fill`, which generate many words at
  once by twisting whole blocks in one loop. All of this is proved to agree with the generic
  implementation.
- `Random.Engine.Philox`: a generic implementation of the counter-based Philox generators of
  Salmon, Moraes, Dror and Shaw, with the Philox4x32-10, Philox4x64-10, Philox2x32-10 and
  Philox2x64-10 configurations and a `Std.Stream` interface. The bijection `Config.philox`
  computes any block of output directly from a key and a counter. The engine follows
  `std::philox_engine` from C++26, so outputs agree with `std::philox4x32` and `std::philox4x64`,
  and the bijections agree with the Random123 library. NumPy's `Philox(key=k, counter=c)`
  increments its counter before each block, so it gives the same outputs as `Philox4x64.ofKey k`
  with the counter `c + 1`.
- `Random.Engine.Philox.Philox4`: fast implementations of Philox4x32-10 and Philox4x64-10 on
  `UInt32` and `UInt64` words (`Philox4x32` and `Philox4x64`), with the same outputs as the
  generic ones and conversions to and from their states. All of this is proved to agree with the
  generic implementation.
- `Random.Engine.LinearCongruential`: a generic implementation of linear congruential generators,
  after `std::linear_congruential_engine`, with the `minstd_rand0` and `minstd_rand`
  configurations. `Random.Engine.LinearCongruential.MinStd` has fast versions on `UInt32` words
  (`MinStdRand0` and `MinStdRand`), proved to agree with the generic ones.
- `Random.Engine.SubtractWithCarry`: a generic implementation of the subtract-with-carry
  generators of Marsaglia and Zaman, after `std::subtract_with_carry_engine`, with the
  `ranlux24_base` and `ranlux48_base` configurations. `Random.Engine.SubtractWithCarry.RanluxBase`
  has fast versions on `UInt32` and `UInt64` words (`Ranlux24Base` and `Ranlux48Base`), proved to
  agree with the generic ones.
- `Random.Engine.DiscardBlock`, `Random.Engine.ShuffleOrder` and `Random.Engine.IndependentBits`:
  the engine adaptors `std::discard_block_engine`, `std::shuffle_order_engine` and
  `std::independent_bits_engine`, which work with any engine of the `Random.Engine` class, with
  the `ranlux24`, `ranlux48` and `knuth_b` configurations. `Random.Engine.DiscardBlock.Ranlux` and
  `Random.Engine.ShuffleOrder.KnuthB` have fast versions (`Ranlux24`, `Ranlux48` and `KnuthB`) on
  top of the fast base engines, proved to agree with the generic ones.
- `Random.Engine.LinearCongruential.Rand48`: a fast version of `rand48`, the 48-bit generator of
  POSIX's `drand48` and Java's `java.util.Random`, proved to agree with the generic one.
- `Random.Engine.Xoshiro`: a generic implementation of the xoshiro generators of Blackman and
  Vigna with four words of state, with the xoshiro256 and xoshiro128 configurations and the
  scramblers `+`, `++` and `**`, and their jumps. `Random.Engine.Xoshiro.PlusPlus` has fast
  versions of xoshiro256++ and xoshiro128++ (`Xoshiro256PP` and `Xoshiro128PP`), proved to agree
  with the generic ones. Xoshiro256++ is the default generator of Julia and Rust's `SmallRng`.
- `Random.Engine.PCG`: a generic implementation of O'Neill's PCG generators, with the output
  functions `XSH RR`, `XSL RR` and `DXSM` and the configurations `pcg32`, `pcg64`, `pcg64_mcg`
  and `pcg64_dxsm`, their reference seeding and jumps. `Random.Engine.PCG.Fast` has fast versions
  (`PCG32`, `PCG64` and `PCG64DXSM`), proved to agree with the generic ones. PCG64 is the default
  generator of NumPy.
- `Random.Engine.ChaCha`: Bernstein's ChaCha stream cipher with 8, 12 or 20 rounds, a 64-bit
  block counter and a 64-bit stream number, as a counter-based generator. ChaCha12 is Rust's
  `StdRng`.
- `Random.Engine.SplitMix`: the SplitMix64 generator of Steele, Lea and Flood, used to fill the
  states of other generators from a 64-bit seed.
- `Random.Engine.SFC`: Doty-Humphrey's SFC64 small fast chaotic generator.
- `Random.Engine.LaggedFibonacci`: a generic implementation of additive lagged Fibonacci
  generators, with the configuration of glibc's `random()`.

All the generators and adaptors of the C++ standard library `<random>` are included, and each
predefined engine gives the 10000th output that the C++ standard requires.

```lean
import Random

open Random.MersenneTwister

#eval (mt19937.init 5489).next.1.toNat -- 3499211612
#eval (MT19937.init 5489).next.1 -- 3499211612

open Random.Philox

#eval Philox4x32.init.next.1 -- 3587538684
-- #v[1713891541, 3781805453, 3159862348, 2600524760]
#eval Philox4x32.philox #v[0, 0] #v[0, 0, 0, 0]

open Random.DiscardBlock Random.ShuffleOrder

#eval (Ranlux24.init.update 9999).next.1 -- 9901578
#eval (KnuthB.init.update 9999).next.1 -- 1112339016
```

The Mersenne Twister code comes from `Batteries.Data.Random.MersenneTwister`, where it lived in
the `Batteries.Random.MersenneTwister` namespace.

### Seeding

- `Random.Seed.InitByArray`: `MT19937.initByArray`, the `init_by_array` seeding of the
  reference implementation of MT19937, as used by Python and by NumPy's legacy seeding with
  arrays.
- `Random.Seed.SeedSeq`: `std::seed_seq` of C++ and the seeding of every C++ engine from one, as
  in `std::mt19937 g(seq)`.
- `Random.Seed.SeedSequence`: seed sequences with an entropy pool, by Kern's design after
  O'Neill's `seed_seq_fe`, as `numpy.random.SeedSequence`, with `spawn`. NumPy uses it to seed all
  its bit generators.
- `Random.Seed.SplitMix`: filling the states of xoshiro generators with SplitMix64, as Vigna
  recommends and Rust's `seed_from_u64` does.
- `Random.Seed.SHA2`: the SHA-256 and SHA-512 hash functions, for seeding procedures that hash
  their seeds, as Julia's and Python's. Not for cryptographic uses.

### Uniform numbers

- `Random.Uniform.Bits`: numbers of `k` bits from words, the first word lowest (as Python's
  `getrandbits`) or highest (as NumPy's 64-bit numbers from 32-bit words).
- `Random.Uniform.Int`: integers below a bound by Lemire's method, rejection, the modulo method,
  Canon's method, division, and combining draws beyond an engine's range, as C++, Python, Java,
  Rust, Julia and NumPy use them.
- `Random.Uniform.Float`: floating point numbers in `[0, 1)` from words, as most languages make
  them, and `std::generate_canonical` of C++.

### Distributions and sampling

- `Random.Distribution.Ziggurat`: the ziggurat method for normal and exponential deviates, in the
  integer form of Marsaglia and Tsang (NumPy, Julia) and the double form of Doornik (Rust), with
  each library's tables in `Random.Distribution.Ziggurat.*`.
- `Random.Distribution.Normal`: the polar method (Java, C++, NumPy's legacy), the Box–Muller method
  and the ratio of uniforms (Python), and the normal quantile function AS 241 (R).
- `Random.Sample.Shuffle`: Fisher–Yates shuffles down and up, the inside-out shuffle and Sattolo's
  algorithm.
- `Random.Sample.Choose`: sampling without replacement from a pool, by rejection and by Floyd's
  algorithm, and weighted choice by binary search in running sums.

### Compatibility

The random numbers of other languages are reproduced exactly: from the same seed, these give the
same values as the original functions, in the same order. Python's `gauss`, `normalvariate` and
`expovariate` and R's `rnorm` call the C library's `log`, `exp`, `sin` or `cos`, as the originals
do, so they agree when both run on the same platform.

Each of these modules only sets up the algorithms of the generic layers above as the original does:
which engine and seeding, which way of making uniform numbers, and which methods for deviates and
sampling.

States can also be carried over in the forms in which the originals save them, so a port can pick
up where a run of the original left off: Python's `getstate`/`setstate`, the `state` property of
NumPy's bit generators and `RandomState.get_state`/`set_state`, R's `.Random.seed`, the fields of
Java's `Random` that it serializes, glibc's `seed48`, and the text states of C++ engines. Rust's and
Julia's generators take their states as they are, through `fromSeed`, `fromStateIncr`, `setWordPos`
and `Xoshiro.ofState`. The Mersenne Twister of Python, NumPy, R and C++ keeps its state as the
reference implementation does, a block of words and a position; `MT19937.toBlock` and
`MT19937.ofBlock` convert to and from that form.

- `Random.Compat.Cpp`: the distributions of libstdc++ (GCC's C++ library) on any engine:
  `uniform_int_distribution`, `uniform_real_distribution`, `exponential_distribution`,
  `bernoulli_distribution`, `normal_distribution` and `std::shuffle`. The standard leaves their
  algorithms to each library, so other C++ libraries can give other values.
  - `Random.Compat.Cpp.State`: the text states of `os << e` and `is >> e` of the engines and
    adaptors of `<random>`, in the format of libstdc++.
- `Random.Compat.Glibc`: the C library's `rand`, `srand`, `random`, `srandom`, `drand48`,
  `lrand48`, `mrand48`, `srand48` and `seed48`, as in glibc (GNU's C library), which give the same
  values as glibc.
- `Random.Compat.Java`: Java's `java.util.Random`, on the 48-bit generator `Rand48`, with
  `nextInt`, `nextLong`, their bounded versions, `nextBoolean`, `nextFloat`, `nextDouble`,
  `nextGaussian` (with fdlibm's `log`, as `StrictMath.log`), `nextBytes` and
  `Collections.shuffle`, which give the same values as Java.
- `Random.Compat.Julia`: Julia's `Random` standard library, which gives the same values as Julia.
  - `Random.Compat.Julia.Xoshiro`: Julia's default `Xoshiro` generator, seeded through SHA-256 as
    `Random.seed!` and `Xoshiro(seed)` seed it, with `jump128` and `jump192`.
  - `Random.Compat.Julia.Random`: `rand` for bits, `Bool`, `Float64`, `Float32`, integer ranges
    and collections, the bulk array forms, `randn`, `randexp`, `shuffle`, `randperm` and
    `randcycle`.
- `Random.Compat.NumPy`: NumPy's `numpy.random`, which gives the same values as NumPy 2.
  - `Random.Compat.NumPy.BitGenerator`: the bit generators `PCG64`, `PCG64DXSM`, `SFC64`,
    `MT19937` and `Philox`, seeded through `SeedSequence` as NumPy seeds them, with `MT19937`'s
    legacy seeding too.
  - `Random.Compat.NumPy.Generator`: `Generator` and `default_rng`, with `random`, `integers`,
    `uniform`, `standard_normal`, `normal`, `standard_exponential`, `exponential`, `shuffle`,
    `permutation`, `choice` (with or without replacement, with weights) and `bytes`.
  - `Random.Compat.NumPy.RandomState`: the legacy `RandomState`, with `random_sample`, `randint`,
    `uniform`, `standard_normal` (polar), `normal`, `standard_exponential`, `exponential`,
    `shuffle`, `permutation`, `choice` and `bytes`.
- `Random.Compat.Python`: Python's `random` module (`random.Random`) on top of `MT19937`: seeding
  from an integer, a `str` or `bytes`, `random`, `getrandbits`, `randrange`, `randint`, `choice`,
  `choices`, `shuffle`, `sample`, `uniform`, `gauss`, `normalvariate`, `expovariate` and
  `randbytes`, which give the same values as CPython.
- `Random.Compat.R`: R's default random numbers (`"Mersenne-Twister"`, `"Inversion"` and
  `"Rejection"`) on top of `MT19937`: `set.seed`, `runif`, `rnorm`, `sample` and `qnorm`, which
  give the same values as R.
- `Random.Compat.Rust`: Rust's `rand` crates, which give the same values as `rand` 0.10.
  - `Random.Compat.Rust.Generators`: `StdRng` (ChaCha12) and the other ChaCha generators of
    `rand_chacha` and `chacha20` (with `wordPos`, `setWordPos` and `setStream`), `SmallRng`
    (Xoshiro256++) and `Xoshiro128PlusPlus`, and `Pcg32`, `Pcg64`, `Pcg64Mcg` and `Pcg64Dxsm` of
    `rand_pcg` (with `advance`), each with `fromSeed` and `seedFromU64`.
  - `Random.Compat.Rust.RngExt`: `random` (integers, `bool`, `f64`, `f32`, `Open01`,
    `OpenClosed01`), `randomRange` (integers of any width, `usize` and floats), `randomBool`,
    `randomRatio`, `fill`, and the slice methods `shuffle`, `partialShuffle`, `choose`, `sample`,
    `chooseWeighted`, with `index::sample` and `WeightedIndex`.
  - `Random.Compat.Rust.Distr`: `StandardNormal`, `Normal`, `Exp1` and `Exp` of `rand_distr`.

## Usage

Add this to your `lakefile.toml`:

```toml
[[require]]
name = "lean4-random"
git = "https://github.com/fgdorais/lean4-random"
rev = "main"
```

Use `rev = "nightly-testing"` to follow the Lean nightly toolchain that Batteries is tested
with on [leanprover/downstream-lean4](https://github.com/leanprover/downstream-lean4).

### Porting a program

Each call takes the state and returns the new one with its result, so a port passes the state along
where the original kept it hidden. This Python program
```python
import random
rng = random.Random(42)
rolls = [rng.randint(1, 6) for _ in range(5)]
```
becomes
```lean
import Random

open Random.Python

def rolls : List Int := Id.run do
  let mut rng := Random.seed 42
  let mut xs := #[]
  for _ in [0:5] do
    let (x, r) := rng.randint 1 6
    xs := xs.push x
    rng := r
  return xs.toList

#eval rolls -- [6, 1, 1, 6, 3]
```
and NumPy's `rng = np.random.default_rng(42)` followed by `rng.integers(0, 10)` is
```lean
import Random

open Random.NumPy

#eval (defaultRng 42).integers 0 10 |>.1 -- 0
```
To pick up a state saved by the original, such as the result of Python's `random.getstate()`, pass
it to the matching function, here `Random.setstate`.

## Contributing

The open work is listed in [issue #21](https://github.com/fgdorais/lean4-random/issues/21), and
[CONTRIBUTING.md](CONTRIBUTING.md) explains where new code goes and how it is tested. Please
comment on the issue before you start.

## Branches and workflows

The `main` branch is on the toolchain of Batteries `main`, and the `nightly-testing` branch is on
the toolchain of the `green` branch of downstream-lean4. The workflows that keep them up to date
are described in the [Batteries cell template][template].

[template]: https://github.com/leanprover-community/batteries-cell-template
