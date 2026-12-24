# lean4-random

Pseudorandom number generators for Lean 4.

This is a half-cell of the [Batteries Cell Network][template]: it follows the toolchains of
[Batteries](https://github.com/leanprover-community/batteries) and can be safely imported
together with Batteries and the other cells, but it doesn't require Batteries. Its only
requirement is the half-cell [lean4-scalar-arrays](https://github.com/fgdorais/lean4-scalar-arrays).

## Contents

- `Random.MersenneTwister`: a generic implementation of the Mersenne Twister generator of
  Matsumoto and Nishimura, with the standard 32-bit MT19937 and 64-bit MT19937-64
  configurations, and a `Std.Stream` interface. Seeding follows the reference implementations,
  with the same default seed `5489`, so outputs agree with `std::mt19937` and `std::mt19937_64`,
  and with NumPy's legacy seeding (`RandomState(seed)` or `MT19937()._legacy_seeding(seed)`).
  NumPy's `MT19937(seed)` and `default_rng(seed)` hash their seeds with `SeedSequence` instead,
  which is not implemented.
- `Random.MersenneTwister.MT19937`: fast implementations of MT19937 and MT19937-64 on `UInt32`
  and `UInt64` words (`MT19937` and `MT19937_64`), with their state stored unboxed in a
  `UInt32Array` or `UInt64Array`, the same outputs as the generic ones and conversions to and
  from their states. Besides `next`, they have `fold` and `fill`, which
  generate many words at once by twisting whole blocks in one loop. All of this is proved to agree
  with the generic implementation.
- `Random.MersenneTwister.InitByArray`: `MT19937.initByArray`, the `init_by_array` seeding of the
  reference implementation of MT19937, as used by Python and by NumPy's legacy seeding with arrays.
- `Random.Philox`: a generic implementation of the counter-based Philox generators of Salmon,
  Moraes, Dror and Shaw, with the Philox4x32-10, Philox4x64-10, Philox2x32-10 and Philox2x64-10
  configurations and a `Std.Stream` interface. The bijection `Config.philox` computes any block of
  output directly from a key and a counter. The engine follows `std::philox_engine` from C++26,
  so outputs agree with `std::philox4x32` and `std::philox4x64`, and the bijections agree with
  the Random123 library. NumPy's `Philox(key=k, counter=c)` increments its counter before each
  block, so it gives the same outputs as `Philox4x64.ofKey k` with the counter `c + 1`.
- `Random.Philox.Philox4`: fast implementations of Philox4x32-10 and Philox4x64-10 on `UInt32` and
  `UInt64` words (`Philox4x32` and `Philox4x64`), with the same outputs as the generic ones and
  conversions to and from their states. All of this is proved to agree with the generic
  implementation.
- `Random.LinearCongruential`: a generic implementation of linear congruential generators, after
  `std::linear_congruential_engine`, with the `minstd_rand0` and `minstd_rand` configurations.
  `Random.LinearCongruential.MinStd` has fast versions on `UInt32` words (`MinStdRand0` and
  `MinStdRand`), proved to agree with the generic ones.
- `Random.SubtractWithCarry`: a generic implementation of the subtract-with-carry generators of
  Marsaglia and Zaman, after `std::subtract_with_carry_engine`, with the `ranlux24_base` and
  `ranlux48_base` configurations. `Random.SubtractWithCarry.RanluxBase` has fast versions on
  `UInt32` and `UInt64` words (`Ranlux24Base` and `Ranlux48Base`), proved to agree with the
  generic ones.
- `Random.DiscardBlock`, `Random.ShuffleOrder` and `Random.IndependentBits`: the engine adaptors
  `std::discard_block_engine`, `std::shuffle_order_engine` and `std::independent_bits_engine`,
  which work with any engine of the `Random.Engine` class, with the `ranlux24`, `ranlux48` and
  `knuth_b` configurations. `Random.DiscardBlock.Ranlux` and `Random.ShuffleOrder.KnuthB` have
  fast versions (`Ranlux24`, `Ranlux48` and `KnuthB`) on top of the fast base engines, proved to
  agree with the generic ones.
- `Random.Cpp.SeedSeq`: `std::seed_seq` and the seeding of every engine above from one, as in
  `std::mt19937 g(seq)`.
- `Random.Cpp.Distribution`: `std::generate_canonical` and the distributions of libstdc++ (GCC's
  C++ library) on any engine: `uniform_int_distribution`, `uniform_real_distribution`,
  `exponential_distribution`, `bernoulli_distribution`, `normal_distribution` and `std::shuffle`.
  The standard leaves their algorithms to each library, so other C++ libraries can give other
  values.

The random numbers of other languages are reproduced exactly: from the same seed, these give the
same values as the original functions, in the same order. Python's `gauss`, `normalvariate` and
`expovariate`, R's `rnorm`, Julia's `randn` and `randexp` and the C++ distributions call the C
library's `log`, `exp`, `sin` or `cos`, as the originals do, so they agree when both run on the same
platform. Julia uses its own `log1p` and `exp` in the tails of `randn` and `randexp`, and those can
differ in the last bit (about once in 2,000,000 deviates in testing).

- `Random.Glibc`: the C library's `rand`, `srand`, `random`, `srandom`, `drand48`, `lrand48`,
  `mrand48` and `srand48`, as in glibc (GNU's C library), which give the same values as glibc.
- `Random.Java`: Java's `java.util.Random`, a 48-bit linear congruential generator, with `nextInt`,
  `nextLong`, their bounded versions, `nextBoolean`, `nextFloat`, `nextDouble`, `nextGaussian`
  (with fdlibm's `log`, as `StrictMath.log`), `nextBytes` and `Collections.shuffle`, which give the
  same values as Java.
- `Random.Julia`: Julia's default random numbers (`Xoshiro`, Xoshiro256++ seeded through SHA2-256,
  as in `Xoshiro(seed)` and `Random.seed!(seed)`): `rand` of integers, booleans, floats, ranges,
  collections and arrays (with Julia's interleaved bulk generation), `randn`, `randexp` and their
  arrays (with Julia's ziggurat tables), `shuffle!`, `randperm`, `randcycle` and the jumps
  `jump_128!` and `jump_192!`, which give the same values as Julia 1.13.
- `Random.Python`: Python's `random` module (`random.Random`) on top of `MT19937`: seeding from an
  integer, `random`, `getrandbits`, `randrange`, `randint`, `choice`, `choices`, `shuffle`,
  `sample`, `uniform`, `gauss`, `normalvariate`, `expovariate` and `randbytes`, which give the same
  values as CPython.
- `Random.R`: R's default random numbers (`"Mersenne-Twister"`, `"Inversion"` and `"Rejection"`)
  on top of `MT19937`: `set.seed`, `runif`, `rnorm`, `sample` and `qnorm`, which give the same
  values as R.

All the generators and adaptors of the C++ standard library `<random>` are included, and each
predefined engine gives the 10000th output that the C++ standard requires.

```lean
import Random

open Random.MersenneTwister

#eval (mt19937.init 5489).next.1 -- 3499211612
#eval (MT19937.init 5489).next.1 -- 3499211612

open Random.Philox

#eval Philox4x32.init.next.1 -- 3587538684
#eval Philox4x32.philox #v[0, 0] #v[0, 0, 0, 0] -- #v[1713891541, 3781805453, 3159862348, 2600524760]

open Random.DiscardBlock Random.ShuffleOrder

#eval (Ranlux24.init.update 9999).next.1 -- 9901578
#eval (KnuthB.init.update 9999).next.1 -- 1112339016

open Random.Cpp

#eval (uniformInt MT19937.init 1 6).1 -- 5, as `std::uniform_int_distribution<int>(1, 6)(g)`

open Random.Julia

#eval ((Xoshiro.new 42).randRange 1 6).1 -- 4, as `rand(Xoshiro(42), 1:6)`
```

The Mersenne Twister code comes from `Batteries.Data.Random.MersenneTwister`, where it lived in
the `Batteries.Random.MersenneTwister` namespace.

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

## Branches and workflows

The `main` branch is on the toolchain of Batteries `main`, and the `nightly-testing` branch is on
the toolchain of the `green` branch of downstream-lean4. The workflows that keep them up to date
are described in the [Batteries cell template][template].

[template]: https://github.com/leanprover-community/batteries-cell-template
