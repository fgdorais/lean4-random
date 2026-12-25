/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Init

public section

/-! # Bits from words

Ways of making uniform numbers of `k` bits from words of `w` bits, given by `next : σ → Nat × σ`:

- `highBits`: the high `k` bits of one word, for `k ≤ w`, as Python's `getrandbits` for `k ≤ 32`.
- `lowFirst`: `⌈k / w⌉` words, the first one lowest, the last one shifted right to keep its high
  bits, as Python's `getrandbits` and Rust's `u128` from two `u64`.
- `highFirst`: `⌈k / w⌉` words, the first one highest, the last one truncated to its low bits, as
  NumPy's `uint64` from two 32-bit words of `MT19937`.
-/

namespace Random.Uniform

/-- The high `k` bits of a word of `w` bits, for `k ≤ w`. -/
@[inline] def highBits (next : σ → Nat × σ) (w k : Nat) (s : σ) : Nat × σ :=
  let (x, s) := next s
  (x >>> (w - k), s)

/-- A number of `k` bits from `⌈k / w⌉` words, the first one lowest; the last one keeps its high
bits. -/
def lowFirst (next : σ → Nat × σ) (w k : Nat) (s : σ) : Nat × σ :=
  loop k 0 0 s
where
  /-- Add words above the `shift` bits of `acc`, while `k` bits remain. -/
  loop (k shift acc : Nat) (s : σ) : Nat × σ :=
    if _ : k ≤ w ∨ w = 0 then
      let (x, s) := next s
      (acc + (x >>> (w - k)) <<< shift, s)
    else
      let (x, s) := next s
      loop (k - w) (shift + w) (acc + x <<< shift) s
  termination_by k
  decreasing_by lia

/-- A number of `k` bits from `⌈k / w⌉` words, the first one highest; the last one keeps its low
bits. -/
def highFirst (next : σ → Nat × σ) (w k : Nat) (s : σ) : Nat × σ :=
  loop k 0 s
where
  /-- Shift in words while `k` bits remain. -/
  loop (k acc : Nat) (s : σ) : Nat × σ :=
    if _ : k ≤ w ∨ w = 0 then
      let (x, s) := next s
      (acc <<< k + x % 2 ^ k, s)
    else
      let (x, s) := next s
      loop (k - w) (acc <<< w + x) s
  termination_by k
  decreasing_by lia

end Random.Uniform
