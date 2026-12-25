/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Std.Data.HashSet

public section

/-! # Sampling

The methods that libraries use to choose elements, with `below : Nat → σ → Nat × σ` giving a
uniform number below its argument:

- `pool`: sampling without replacement from a pool, replacing each chosen element with the last
  remaining one, as Python's `sample` for small sets and R's `sample`.
- `rejection`: sampling without replacement by drawing indices until they are new, as Python's
  `sample` for large sets.
- `floyd`: Floyd's algorithm for a set of distinct numbers, as NumPy's `choice`.
- `cumulativeSums` and `bisectRight`: weighted choice by binary search of a uniform number in the
  running sums of the weights, as Python's `choices` and NumPy's `choice`.

### References:

- Bentley, Jon and Floyd, Bob (1987), [**Programming pearls: A sample of brilliance**](
  https://doi.org/10.1145/30401.315746), Commun. ACM 30, No. 9, 754-757.
-/

namespace Random.Choose

/-- `k` distinct indices below `n`, chosen in order from a pool of the indices not chosen yet: the
index at position `j = below m` of the pool of size `m` is chosen and replaced by the last one of
the pool. It is `k` draws for `k ≤ n`. -/
def pool (below : Nat → σ → Nat × σ) (n k : Nat) (s : σ) : Array Nat × σ :=
  loop (Array.range n) (.emptyWithCapacity k) k s
where
  /-- Choose `k` more indices from the pool `p`. -/
  loop (p r : Array Nat) (k : Nat) (s : σ) : Array Nat × σ :=
    match k with
    | 0 => (r, s)
    | k+1 =>
      if p.isEmpty then (r, s) else
      let (j, s) := below p.size s
      loop (p.setIfInBounds j p.back!).pop (r.push p[j]!) k s

/-- `k` distinct indices below `n`, chosen in order by drawing `below n` until the index is new;
`k` must be at most `n`. -/
def rejection (below : Nat → σ → Nat × σ) (n k : Nat) (s : σ) : Array Nat × σ :=
  loop {} (.emptyWithCapacity k) k s
where
  /-- Choose `k` more indices not in `t`. -/
  loop (t : Std.HashSet Nat) (r : Array Nat) (k : Nat) (s : σ) : Array Nat × σ :=
    match k with
    | 0 => (r, s)
    | k+1 =>
      let (j, s) := fresh t s
      loop (t.insert j) (r.push j) k s
  /-- Draw an index not in `t`. -/
  fresh (t : Std.HashSet Nat) (s : σ) : Nat × σ :=
    let (j, s) := below n s
    if j ∈ t then fresh t s else (j, s)
  partial_fixpoint

/-- Floyd's algorithm: `k` distinct numbers below `n`, for `k ≤ n`, as `v = below (j + 1)` for `j`
from `n - k` to `n - 1`, replaced by `j` if already chosen. The numbers are in the order of the
algorithm, which is not uniformly random; NumPy shuffles them after. -/
def floyd (below : Nat → σ → Nat × σ) (n k : Nat) (s : σ) : Array Nat × σ :=
  loop (n - k) {} (.emptyWithCapacity k) k s
where
  /-- Choose `k` more numbers, the next one below `j + 1`. -/
  loop (j : Nat) (t : Std.HashSet Nat) (r : Array Nat) (k : Nat) (s : σ) : Array Nat × σ :=
    match k with
    | 0 => (r, s)
    | k+1 =>
      let (v, s) := below (j + 1) s
      let v := if v ∈ t then j else v
      loop (j + 1) (t.insert v) (r.push v) k s

/-- The running sums of `w`, as Python's `itertools.accumulate` and NumPy's `cumsum`: the first sum
is the first weight itself, not `0 + w[0]`. -/
def cumulativeSums (w : Array Float) : Array Float :=
  (w.foldl (init := (#[], 0.0)) fun (c, t) x =>
    let t := if c.isEmpty then x else t + x
    (c.push t, t)).1

/-- The number of the first `hi` elements of the sorted array `a` that are at most `x`, as Python's
`bisect.bisect_right(a, x, 0, hi)` and NumPy's `searchsorted(x, side='right')` for `hi = a.size`. -/
def bisectRight (a : Array Float) (x : Float) (hi : Nat := a.size) : Nat :=
  loop 0 hi
where
  /-- Binary search in `[lo, hi)`. -/
  loop (lo hi : Nat) : Nat :=
    if lo < hi then
      let mid := (lo + hi) / 2
      if x < a[mid]! then loop lo mid else loop (mid + 1) hi
    else lo
  termination_by hi - lo

end Random.Choose
