/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.MersenneTwister.InitByArray
public import Std.Data.HashSet

public section

/-! # Python's `random` module

`Random.Python.Random` reproduces the generator `random.Random` of Python's standard library
module `random`, and so also its module level functions such as `random.random()` and
`random.randint(a, b)`: from the same integer seed, the functions here return the same values as
their Python namesakes, in the same order, and leave the generator in the same state.

The generator is MT19937. `Random.seed` seeds it from the 32-bit words of the absolute value of the
seed, as Python does for an `int` seed. Other kinds of Python seeds are not supported: a `str`,
`bytes` or `bytearray` seed `a` is first turned into the integer
`int.from_bytes(a + sha512(a).digest())`, which can be computed in Python and passed to `seed`.

All functions follow CPython 3.13 (`Lib/random.py` and `Modules/_randommodule.c`), which agrees
with all Python versions from 3.2 on, except where noted. The ones that use floating point
functions (`gauss`, `normalvariate`, `expovariate` and `sample` for more than 5 elements) call the
C library's `log`, `exp`, `sin` and `cos`, as Python does, so they agree when both run on the same
platform.

Sample usage:
```
import Random.Python

open Random.Python

#eval (Random.seed 42).random.1 -- 0.6394267984578837
#eval (Random.seed 42).randint 1 6 |>.1 -- 6
```
-/

namespace Random.Python
open Random.MersenneTwister

/-- The state of Python's `random.Random`: a Mersenne Twister and the second value of the last pair
of normal deviates of `gauss`, if it hasn't been used yet. -/
structure Random where
  /-- The Mersenne Twister. -/
  mt : MT19937
  /-- The next value of `gauss`, if any. -/
  gaussNext : Option Float := none

namespace Random

/-- The 32-bit words of `n`, least significant first; at least one. -/
def seedKey (n : Nat) (key : Array UInt32 := #[]) : Array UInt32 :=
  let key := key.push n.toUInt32
  if h : n < 2 ^ 32 then key else seedKey (n / 2 ^ 32) key
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide) (Nat.le_of_not_lt h)) (by decide)

/-- `random.seed(a)` for an integer `a`, or `random.Random(a)`: Python seeds MT19937 with
`init_by_array` from the 32-bit words of `|a|`, least significant first. -/
def seed (a : Int) : Random := ⟨.initByArray (seedKey a.natAbs), none⟩

instance : Inhabited Random := ⟨seed 0⟩

/-- The next 32-bit word of the Mersenne Twister. -/
@[inline] def next (s : Random) : UInt32 × Random :=
  let (x, mt) := s.mt.next
  (x, { s with mt })

/-- `random.random()`: a float in `[0, 1)`, a multiple of `2⁻⁵³` made from the high 27 bits of a
word and the high 26 bits of the next. -/
def random (s : Random) : Float × Random :=
  let (a, s) := s.next
  let (b, s) := s.next
  let a := (a >>> 5).toFloat
  let b := (b >>> 6).toFloat
  ((a * 67108864.0 + b) * (1.0 / 9007199254740992.0), s)

/-- `random.getrandbits(k)`: a natural number below `2 ^ k`, made from `⌈k / 32⌉` words, the first
one least significant; the last word is shifted right to drop its extra low bits. -/
def getrandbits (s : Random) (k : Nat) : Nat × Random :=
  if k = 0 then (0, s) else
  if k ≤ 32 then
    let (x, s) := s.next
    ((x >>> (32 - k).toUInt32).toNat, s)
  else loop s k 0 0
where
  /-- Words for the remaining `k` bits, from bit `b` on. -/
  loop (s : Random) (k b x : Nat) : Nat × Random :=
    if k = 0 then (x, s) else
    let (w, s) := s.next
    let w := if k < 32 then w >>> (32 - k).toUInt32 else w
    loop s (k - min k 32) (b + 32) (x ||| w.toNat <<< b)
  termination_by k
  decreasing_by lia

/-- `random.randbytes(n)`: the `n` little endian bytes of `getrandbits(8 * n)`. -/
def randbytes (s : Random) (n : Nat) : ByteArray × Random :=
  let (x, s) := s.getrandbits (8 * n)
  (loop x n (.emptyWithCapacity n), s)
where
  /-- The `n` low bytes of `x`, least significant first. -/
  loop (x : Nat) : Nat → ByteArray → ByteArray
    | 0, b => b
    | n+1, b => loop (x >>> 8) n (b.push x.toUInt8)

/-- `random._randbelow(n)`, which is also `random.randrange(n)`: a natural number below `n`, by drawing `getrandbits(k)`, where `k` is
the bit length of `n`, until it is below `n`. It is `0` without drawing when `n = 0`; Python doesn't
call it then. -/
def randbelow (s : Random) (n : Nat) : Nat × Random :=
  if n = 0 then (0, s) else loop s
where
  /-- Draw until below `n`. -/
  loop (s : Random) : Nat × Random :=
    let (x, s) := s.getrandbits (n.log2 + 1)
    if x < n then (x, s) else loop s
  partial_fixpoint

/-- `random.randrange(start, stop, step)`: a random element of `range(start, stop, step)`. It is
`start` without drawing when the range is empty or `step = 0`, where Python raises an error. -/
def randrange (s : Random) (start stop : Int) (step : Int := 1) : Int × Random :=
  let width := stop - start
  let n := if step > 0 then (width + step - 1).fdiv step
    else if step < 0 then (width + step + 1).fdiv step else 0
  if n ≤ 0 then (start, s) else
  let (x, s) := s.randbelow n.toNat
  (start + step * x, s)

/-- `random.randint(a, b)`: an integer between `a` and `b`, both included. It is `a` without
drawing when `b < a`, where Python raises an error. -/
def randint (s : Random) (a b : Int) : Int × Random :=
  if b < a then (a, s) else
  let (x, s) := s.randbelow (b - a + 1).toNat
  (a + x, s)

/-- `random.choice(seq)`: a random element of `seq`, which must not be empty. -/
def choice [Inhabited α] (s : Random) (seq : Array α) : α × Random :=
  let (i, s) := s.randbelow seq.size
  (seq[i]!, s)

/-- `random.shuffle(x)`: shuffles `x` by swapping, for `i` from `x.size - 1` down to `1`, the
element at `i` with the one at `randbelow(i + 1)`. -/
def shuffle (s : Random) (x : Array α) : Array α × Random :=
  loop s x x.size
where
  /-- Shuffle the first `i` elements. -/
  loop (s : Random) (x : Array α) : Nat → Array α × Random
    | 0 | 1 => (x, s)
    | i+1 =>
      let (j, s) := s.randbelow (i + 1)
      loop s (x.swapIfInBounds i j) i

/-- `random.sample(population, k)`: `k` distinct elements of `population`, as a list in selection
order. It is the first `k` elements without drawing when `k > population.size`, where Python
raises an error. -/
def sample [Inhabited α] (s : Random) (population : Array α) (k : Nat) : Array α × Random :=
  let n := population.size
  if k > n then (population.extract 0 k, s) else
  let setsize := if k > 5 then 21 + 4 ^ (Float.log (3 * k).toFloat / Float.log 4.0).ceil.toUInt64.toNat
    else 21
  if n ≤ setsize then pool s population #[] k else select s #[] (.emptyWithCapacity k) k
where
  /-- Choose `k` more elements from the pool `p`, whose unselected elements come first. -/
  pool (s : Random) (p r : Array α) : Nat → Array α × Random
    | 0 => (r, s)
    | k+1 =>
      let m := population.size - r.size
      let (j, s) := s.randbelow m
      pool s (p.setIfInBounds j p[m - 1]!) (r.push p[j]!) k
  /-- Choose `k` more indices not in `t` and their elements. -/
  select (s : Random) (r : Array α) (t : Std.HashSet Nat) : Nat → Array α × Random
    | 0 => (r, s)
    | k+1 =>
      let (j, s) := fresh s t
      select s (r.push population[j]!) (t.insert j) k
  /-- Draw an index not in `t`. -/
  fresh (s : Random) (t : Std.HashSet Nat) : Nat × Random :=
    let (j, s) := s.randbelow population.size
    if j ∈ t then fresh s t else (j, s)
  partial_fixpoint

/-- `random.choices(population, k=k)`: `k` elements of `population`, chosen with replacement, each
as `population[floor(random() * n)]`; `population` must not be empty. -/
def choices [Inhabited α] (s : Random) (population : Array α) (k : Nat := 1) :
    Array α × Random :=
  loop s (.emptyWithCapacity k) k
where
  /-- Choose `k` more elements. -/
  loop (s : Random) (r : Array α) : Nat → Array α × Random
    | 0 => (r, s)
    | k+1 =>
      let (u, s) := s.random
      loop s (r.push population[(u * population.size.toFloat).floor.toUInt64.toNat]!) k

/-- The index of the first element of the sorted array `a` that is greater than `x`, looking at the
first `hi` elements only, as `bisect.bisect_right(a, x, 0, hi)`. -/
private def bisectRight (a : Array Float) (x : Float) (lo hi : Nat) : Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if x < a[mid]! then bisectRight a x lo mid else bisectRight a x (mid + 1) hi
  else lo
termination_by hi - lo

/-- `random.choices(population, cum_weights=cumWeights, k=k)`: `k` elements of `population`,
chosen with replacement, the `i`th one with probability proportional to
`cumWeights[i] - cumWeights[i - 1]`. Both arrays must have the same positive size. -/
def choicesCumWeights [Inhabited α] (s : Random) (population : Array α) (cumWeights : Array Float)
    (k : Nat := 1) : Array α × Random :=
  let total := cumWeights.back!
  loop total s (.emptyWithCapacity k) k
where
  /-- Choose `k` more elements. -/
  loop (total : Float) (s : Random) (r : Array α) : Nat → Array α × Random
    | 0 => (r, s)
    | k+1 =>
      let (u, s) := s.random
      let i := bisectRight cumWeights (u * total) 0 (population.size - 1)
      loop total s (r.push population[i]!) k

/-- `random.choices(population, weights=weights, k=k)`: as `choicesCumWeights` with the running sums
of `weights`, which Python computes with `itertools.accumulate`. -/
def choicesWeights [Inhabited α] (s : Random) (population : Array α) (weights : Array Float)
    (k : Nat := 1) : Array α × Random :=
  let cumWeights := (weights.foldl (init := (#[], 0.0)) fun (c, t) w =>
    let t := if c.isEmpty then w else t + w
    (c.push t, t)).1
  s.choicesCumWeights population cumWeights k

/-- `random.uniform(a, b)`: `a + (b - a) * random()`. -/
def uniform (s : Random) (a b : Float) : Float × Random :=
  let (u, s) := s.random
  (a + (b - a) * u, s)

/-- `math.pi`. -/
private def pi : Float := 3.141592653589793

/-- `random.gauss(mu, sigma)`: a normal deviate with mean `mu` and standard deviation `sigma`, by the
Box–Muller method; each pair of uniform deviates gives two normal deviates, and the second one is
kept for the next call. -/
def gauss (s : Random) (mu : Float := 0.0) (sigma : Float := 1.0) : Float × Random :=
  match s.gaussNext with
  | some z => (mu + z * sigma, { s with gaussNext := none })
  | none =>
    let (u, s) := s.random
    let (v, s) := s.random
    let x2pi := u * (2.0 * pi)
    let g2rad := Float.sqrt (-2.0 * Float.log (1.0 - v))
    (mu + Float.cos x2pi * g2rad * sigma, { s with gaussNext := some (Float.sin x2pi * g2rad) })

/-- `random.normalvariate(mu, sigma)`: a normal deviate with mean `mu` and standard deviation
`sigma`, by the Kinderman–Monahan ratio of uniforms method. -/
def normalvariate (s : Random) (mu : Float := 0.0) (sigma : Float := 1.0) : Float × Random :=
  let (z, s) := loop (4.0 * Float.exp (-0.5) / Float.sqrt 2.0) s
  (mu + z * sigma, s)
where
  /-- Draw until accepted. -/
  loop (c : Float) (s : Random) : Float × Random :=
    let (u1, s) := s.random
    let (u2, s) := s.random
    let u2 := 1.0 - u2
    let z := c * (u1 - 0.5) / u2
    if z * z / 4.0 ≤ -Float.log u2 then (z, s) else loop c s
  partial_fixpoint

/-- `random.expovariate(lambd)`: an exponential deviate with rate `lambd`. -/
def expovariate (s : Random) (lambd : Float := 1.0) : Float × Random :=
  let (u, s) := s.random
  (-Float.log (1.0 - u) / lambd, s)

end Random

end Random.Python
