/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Compat.NumPy.Generator
public import Random.Distribution.Normal

public section

/-! # NumPy's legacy `RandomState`

`Random.NumPy.RandomState` reproduces `numpy.random.RandomState`, and so also the legacy module
level functions such as `np.random.seed(n)`, `np.random.rand()` and `np.random.randint(a, b)`: from
the same seed, `randomSample`, `randint`, `uniform`, `standardNormal`, `normal`,
`standardExponential`, `exponential`, `shuffle`, `permutation`, `choice` and `bytes` give the same
values as NumPy, one value at a time.

`RandomState(seed)` seeds MT19937 with the reference `init_genrand` for an integer seed and with
`init_by_array` for an array, unlike `MT19937(seed)`, which goes through `SeedSequence`. Its normal
deviates come from the polar method of `Random.Distribution.Normal`, each accepted pair giving two
deviates, and its integers from masked rejection. `standardNormal`, `normal`,
`standardExponential` and `exponential` call the C library's `log`, as NumPy does, so they agree
when both run on the same platform.

This follows `numpy/random/mtrand.pyx` and `numpy/random/src/legacy/legacy-distributions.c` of
NumPy 2, whose legacy streams are frozen.

Sample usage:
```
import Random.Compat.NumPy.RandomState

open Random.NumPy

#eval (RandomState.new 42).randomSample.1 -- 0.374540
#eval (RandomState.new 42).randint 0 10 |>.1 -- 6
```
-/

namespace Random.NumPy

/-- NumPy's `RandomState`: an `MT19937` bit generator and the second value of the last pair of
normal deviates, if it hasn't been used yet. -/
structure RandomState where
  /-- The bit generator. -/
  bitGenerator : MT19937
  /-- The next normal deviate, if any. -/
  gauss : Option Float := none

namespace RandomState

/-- `RandomState(seed)` and `np.random.seed(seed)` for an integer seed below `2 ^ 32`. -/
def new (seed : UInt32) : RandomState := ⟨.legacy seed, none⟩

/-- `RandomState(seed)` and `np.random.seed(seed)` for an array of integers below `2 ^ 32`. -/
def ofArray (seed : Array UInt32) : RandomState := ⟨.legacyArray seed, none⟩

/-- `set_state(('MT19937', key, pos, has_gauss, cached_gaussian))`, with `gauss = some
cached_gaussian` when `has_gauss = 1` and `none` when `has_gauss = 0`. -/
def setState (key : Vector UInt32 624) (pos : Nat) (gauss : Option Float := none) : RandomState :=
  ⟨.setState key pos, gauss⟩

/-- The `key`, `pos` and cached normal deviate of `get_state()`: see `setState`. -/
def getState (r : RandomState) : Vector UInt32 624 × Nat × Option Float :=
  let (key, pos) := r.bitGenerator.getState
  (key, pos, r.gauss)

/-- Lift a function of bit generators. -/
@[inline] private def lift (f : MT19937 → α × MT19937) (r : RandomState) : α × RandomState :=
  let (x, s) := f r.bitGenerator
  (x, { r with bitGenerator := s })

/-- `random_sample()`, `random()` and `rand()`: a double in `[0, 1)`. -/
def randomSample (r : RandomState) : Float × RandomState := lift BitGenerator.nextDouble r

/-- `randint(low, high)`: an integer from `low` up to `high`, excluded, by masked rejection. It is
`low` without drawing for an empty range, where NumPy raises an error. -/
def randint (r : RandomState) (low high : Int) : Int × RandomState :=
  lift (BitGenerator.boundedInt · low (high - 1) (masked := true)) r

/-- `uniform(low, high)`: `low + (high - low) * random_sample()`. -/
def uniform (r : RandomState) (low : Float := 0.0) (high : Float := 1.0) : Float × RandomState :=
  let (u, r) := r.randomSample
  (low + (high - low) * u, r)

/-- `standard_normal()` and `randn()`: a standard normal deviate by the polar method; each accepted
pair of uniform deviates gives two normal deviates, and the first one is kept for the next call. -/
def standardNormal (r : RandomState) : Float × RandomState :=
  match r.gauss with
  | some z => (z, { r with gauss := none })
  | none =>
    let ((x, y), r) := Normal.polar randomSample Float.log false r
    (y, { r with gauss := some x })

/-- `normal(loc, scale)`: `loc + scale * standard_normal()`. -/
def normal (r : RandomState) (loc : Float := 0.0) (scale : Float := 1.0) : Float × RandomState :=
  let (z, r) := r.standardNormal
  (loc + scale * z, r)

/-- `standard_exponential()`: `-log(1 - random_sample())`. -/
def standardExponential (r : RandomState) : Float × RandomState :=
  let (u, r) := r.randomSample
  (-Float.log (1.0 - u), r)

/-- `exponential(scale)`: `scale * standard_exponential()`. -/
def exponential (r : RandomState) (scale : Float := 1.0) : Float × RandomState :=
  let (e, r) := r.standardExponential
  (scale * e, r)

/-- `shuffle(x)`: for `i` from `x.size - 1` down to `1`, swap the element at `i` with the one at
`random_interval(i)`. -/
def shuffle (r : RandomState) (x : Array α) : Array α × RandomState :=
  let (x, g) := Generator.shuffle ⟨r.bitGenerator⟩ x
  (x, { r with bitGenerator := g.bitGenerator })

/-- `permutation(n)`: a random permutation of `0, …, n - 1`, as `shuffle(arange(n))`. -/
def permutation (r : RandomState) (n : Nat) : Array Nat × RandomState := r.shuffle (Array.range n)

/-- `choice(a, size, replace)`: `size` elements of `a`, with replacement from `randint`, or without
replacement from the first `size` elements of `permutation(len(a))`. It is the first `size` elements
of `a` without drawing when `replace` is false and `size > a.size`, where NumPy raises an error. -/
def choice [Inhabited α] (r : RandomState) (a : Array α) (size : Nat) (replace : Bool := true) :
    Array α × RandomState :=
  if replace then loop r (.emptyWithCapacity size) size
  else if size > a.size then (a.extract 0 size, r)
  else
    let (p, r) := r.permutation a.size
    ((p.extract 0 size).map (a[·]!), r)
where
  /-- Draw `k` more elements. -/
  loop (r : RandomState) (out : Array α) : Nat → Array α × RandomState
    | 0 => (out, r)
    | k+1 =>
      let (i, r) := r.randint 0 a.size
      loop r (out.push a[i.toNat]!) k

/-- `choice(a, size, p=p)`: `size` elements of `a` with replacement, the `i`th one with probability
`p[i]`, by `searchsorted` of `random_sample()` in the normalized running sums of `p`. -/
def choiceWeighted [Inhabited α] (r : RandomState) (a : Array α) (p : Array Float) (size : Nat) :
    Array α × RandomState :=
  loop (Generator.cdf p) r (.emptyWithCapacity size) size
where
  /-- Draw `k` more elements. -/
  loop (c : Array Float) (r : RandomState) (out : Array α) : Nat → Array α × RandomState
    | 0 => (out, r)
    | k+1 =>
      let (u, r) := r.randomSample
      loop c r (out.push a[Choose.bisectRight c u]!) k

/-- `bytes(n)`: the little endian bytes of `⌈n / 4⌉` 32-bit words. -/
def bytes (r : RandomState) (n : Nat) : ByteArray × RandomState :=
  let (b, g) := Generator.bytes ⟨r.bitGenerator⟩ n
  (b, { r with bitGenerator := g.bitGenerator })

end RandomState

end Random.NumPy
