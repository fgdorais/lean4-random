/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Init

public section

/-! # Shuffles and permutations

The variants of the Fisher–Yates shuffle that libraries use, with `below : Nat → σ → Nat × σ`
giving a uniform number below its argument, by one of the methods of `Random.Uniform.Int`:

- `fisherYates`: for `i` from the last index down to `1`, swap the elements at `i` and at a
  number below `i + 1`, as Python, Java, NumPy and Rust's `shuffle` before `rand` 0.9; stopping
  at `first` instead of `1` shuffles a tail, as NumPy's `choice`.
- `fisherYatesUp`: the same for `i` from `1` up, as Julia's `shuffle!` and libstdc++'s
  `std::shuffle` with engines of small range.
- `insideOut`: the inside-out version, which builds a permutation of `0, …, n - 1`, as Julia's
  `randperm`.
- `sattolo`: Sattolo's algorithm, which builds a cyclic permutation, as Julia's `randcycle`.

### References:

- Knuth, Donald E. (1997), **The Art of Computer Programming, Vol. 2: Seminumerical
  Algorithms**, 3rd ed., Addison-Wesley, §3.4.2, Algorithm P.

- Sattolo, Sandra (1986), [**An algorithm to generate a random cyclic permutation**](
  https://doi.org/10.1016/0020-0190(86)90073-6), Inf. Process. Lett. 22, No. 6, 315-317.
-/

namespace Random.Shuffle

/-- The Fisher–Yates shuffle, down: for `i` from `a.size - 1` down to `first`, swap the elements at
`i` and at `below (i + 1)`. -/
def fisherYates (below : Nat → σ → Nat × σ) (a : Array α) (s : σ) (first : Nat := 1) :
    Array α × σ :=
  loop a s a.size
where
  /-- Shuffle down from `i - 1`. -/
  loop (a : Array α) (s : σ) : Nat → Array α × σ
    | 0 => (a, s)
    | i+1 =>
      if i < max first 1 then (a, s) else
      let (j, s) := below (i + 1) s
      loop (a.swapIfInBounds i j) s i

/-- The Fisher–Yates shuffle, up: for `i` from `1` to `a.size - 1`, swap the elements at `i` and at
`below (i + 1)`. -/
def fisherYatesUp (below : Nat → σ → Nat × σ) (a : Array α) (s : σ) : Array α × σ :=
  loop a s 1 (a.size - 1)
where
  /-- Swap at `i` and the `k - 1` next indices. -/
  loop (a : Array α) (s : σ) (i : Nat) : Nat → Array α × σ
    | 0 => (a, s)
    | k+1 =>
      let (j, s) := below (i + 1) s
      loop (a.swapIfInBounds i j) s (i + 1) k

/-- The inside-out shuffle: a permutation of `0, …, n - 1`, built by placing `i`, for `i` from `1`
to `n - 1`, at `j = below (i + 1)` and moving the element at `j` to `i`. -/
def insideOut (below : Nat → σ → Nat × σ) (n : Nat) (s : σ) : Array Nat × σ := Id.run do
  let mut a := Array.replicate n 0
  let mut s := s
  for i in [1:n] do
    let (j, s') := below (i + 1) s; s := s'
    a := a.set! i a[j]!
    a := a.set! j i
  return (a, s)

/-- Sattolo's algorithm: a cyclic permutation of `0, …, n - 1`, built as `insideOut` but with
`j = below i`. -/
def sattolo (below : Nat → σ → Nat × σ) (n : Nat) (s : σ) : Array Nat × σ := Id.run do
  let mut a := Array.replicate n 0
  let mut s := s
  for i in [1:n] do
    let (j, s') := below i s; s := s'
    a := a.set! i a[j]!
    a := a.set! j i
  return (a, s)

end Random.Shuffle
