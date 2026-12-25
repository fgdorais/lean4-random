# Contributing to lean4-random

lean4-random exists so that code ported to Lean can reproduce the random numbers of the original
program. An addition is correct when it gives the same values as the original library, bit for bit
and in the same order, from the same seed or saved state. Most of this guide is about keeping the
algorithms generic and checking the results against the original.

## Before you start

The open work is listed in [issue #21](https://github.com/fgdorais/lean4-random/issues/21). Check
its comments to see what is already taken. Then, before you start, comment there with what you plan
to do (which items, and for which languages) and the date by which you expect to open a pull
request. If your plans or your date change, post an update. Announce work that is not on the list
in the same way.

## Layout

The library is organized by algorithm, from generic to specific. Languages are the least
significant level: a language module only chooses among generic algorithms and sets their
parameters.

| Path | Contents |
|---|---|
| `Random/Engine/<Family>.lean` | a generator family, generic (usually on `BitVec`), with its configurations |
| `Random/Engine/<Family>/<Fast>.lean` | fast versions on machine words, proved to agree with the generic one |
| `Random/Seed/` | seeds to states: `init_by_array`, `seed_seq`, `SeedSequence`, SplitMix, SHA-2 |
| `Random/Uniform/` | words to bits, integers in a range and floating point numbers |
| `Random/Distribution/` | non-uniform deviates: normal, exponential, the ziggurat tables |
| `Random/Sample/` | shuffles, sampling without replacement, weighted choice |
| `Random/Compat/<Language>.lean` | one language or library, as settings of the modules above |
| `RandomTest/` | tests, run by `lake build` |

Namespaces leave out the classification level: `Random/Engine/PCG.lean` defines `Random.PCG`, and
`Random/Compat/Python.lean` defines `Random.Python`.

The workflows in `.github/workflows` come from the Batteries cell template: leave them as they are.

## Where new code goes

- **Find the generic algorithm first.** Most libraries share their methods: NumPy, Julia and Rust
  all use ziggurats, Python and Ruby both seed MT19937 with `init_by_array`, and Java, C++ and
  NumPy's legacy `RandomState` all use the polar method. Write the method once in the generic layer,
  with parameters for the points where the libraries differ, and name it after the method, not the
  language.
- **Keep the language module thin.** `Random.Compat.<Language>` defines the language's state type,
  its seeding, and functions named as in the original (`randint`, `runif`, `nextInt`) that call the
  generic code with the language's settings. Anything that another language could reuse belongs in
  the generic layers.
- **Reproduce state too.** Where the original can save and restore its state (Python's `getstate`,
  NumPy's `state`, R's `.Random.seed`, C++'s `operator<<`), provide the import and the export, so
  that a ported program can pick up where the original left off.
- **Engines.** A new generator family gets a generic version that follows the reference description
  closely, and, where speed matters, a fast version on `UInt32`/`UInt64` or scalar arrays with a
  proof that it agrees with the generic one. Register the engine with the `Random.Engine` class.

## Writing code

- **Header and module system.** Start each file with the copyright header and `module`, and put the
  module doc `/-! # Title ... -/` after the imports. Use `public import` and `public section`;
  mark definitions that proofs downstream must unfold with `@[expose]`.
- **Docstrings.** Every public declaration has a docstring. The module doc of a `Compat` module
  names the original functions and versions it reproduces, and says where values may differ, such as
  results that depend on the platform's `log` or `exp`.
- **Pure functions.** Each function takes a state and returns its result with the new state. Keep
  the original's order of draws exactly, including draws that the original discards or caches (such
  as Python's `gauss_next`).
- **Floating point.** Translate the original's operations in the same order, with the same
  constants. Write constants exactly, as `Float.ofBits` of their bits or through Python's
  `float.hex()`, with the decimal in a comment.
- **Style.** Lines of at most 100 characters. Use `lia`, not `omega`. Write loops as structurally
  recursive helpers named `loop` (or `loopPurpose`), not `go`. Give state types an `Inhabited`
  instance.

Lean pitfalls met so far:

- `a * b >>> 32` parses as `a * (b >>> 32)`.
- A `next` that returns a pair should be `@[inline]`, or compiled code allocates the pair; a
  generic loop over an engine should be `@[specialize]`.
- `#eval` prints a `BitVec` in hexadecimal; use `.toNat` in doc examples.
- `lake env lean` can't run code that uses scalar arrays; build a module instead.
- A doc comment can't precede `#guard`; use `--` comments.
- Reducible configurations can break instance search for `BitVec cfg.wordSize` outputs; take the
  output type as an instance-implicit argument.

## Testing

Every addition needs tests in `RandomTest` against values produced by the original library. The
tests are `#guard`s, so `lake build` runs them.

- Generate the expected values with the original program, and put the program and the version
  that produced them in the module doc of the test file, so that anyone can regenerate them.
- Compare floating point numbers through their bits (`Float.toBits`), not their decimal forms.
- Cover each function with a few seeds, including the default seed if the language has one, and
  enough draws to pass through any rejection steps, cache refills and block boundaries (for MT19937,
  more than 624 words).
- For state import and export, check a state taken from the original after some draws, not only a
  freshly seeded one.
- Check the docstring examples: each `#eval ... -- value` comment must be the actual output.

For C++, `g++` (libstdc++) is the usual reference; the C++ standard's "10000th value" requirements
are a quick check for engines.

## Checking

```sh
lake build   # the library and RandomTest, as CI does
```

## Pull requests

Put each item, or each batch from the issue, on its own branch and open one pull request to `main`.
Say in the description which versions of the original library the tests were generated with.
