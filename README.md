# lean4-random

Pseudorandom number generators for Lean 4.

This is a half-cell of the [Batteries Cell Network][template]: it follows the toolchains of
[Batteries](https://github.com/leanprover-community/batteries) and can be safely imported
together with Batteries and the other cells, but it doesn't require Batteries.

## Contents

- `Random.MersenneTwister`: a generic implementation of the Mersenne Twister generator of
  Matsumoto and Nishimura, with the standard 32-bit MT19937 and 64-bit MT19937-64
  configurations, and a `Std.Stream` interface. Seeding follows the reference implementations,
  so outputs agree with `std::mt19937`, `std::mt19937_64` and NumPy's `MT19937`.
- `Random.MersenneTwister.MT19937`: fast implementations of MT19937 and MT19937-64 on `UInt32`
  and `UInt64` words (`MT19937` and `MT19937_64`), with the same outputs as the generic ones and
  conversions to and from their states. Besides `next`, they have `fold` and `fill`, which
  generate many words at once by twisting whole blocks in one loop. All of this is proved to agree
  with the generic implementation.

```lean
import Random

open Random.MersenneTwister

#eval (mt19937.init 5489).next.1 -- 3499211612
#eval (MT19937.init 5489).next.1 -- 3499211612
```

This code comes from `Batteries.Data.Random.MersenneTwister`, where it lived in the
`Batteries.Random.MersenneTwister` namespace.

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
