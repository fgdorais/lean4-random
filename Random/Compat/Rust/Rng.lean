/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public section

/-! # Rust's `Rng` trait

`Random.Rust.Rng` is the interface of the generators of Rust's `rand` crates: `nextU32`, `nextU64`
and `fillBytes`, as `rand_core::Rng`. It is implemented by `StdRng` and the other ChaCha
generators, `SmallRng` and the Xoshiro generators, and the PCG generators of `rand_pcg`.

This also has the helpers of `rand_core` that the generators share: `seedFromU64`, which expands a
64-bit seed into a seed of any size with PCG32 as `SeedableRng::seed_from_u64` does by default,
and the conversions between 32-bit words, 64-bit words and bytes.

This follows `rand_core` 0.10.
-/

namespace Random.Rust

/-- The generators of Rust's `rand` crates, as `rand_core::Rng`. -/
class Rng (σ : Type) where
  /-- `next_u32`: the next 32-bit word. -/
  nextU32 : σ → UInt32 × σ
  /-- `next_u64`: the next 64-bit word. -/
  nextU64 : σ → UInt64 × σ
  /-- `fill_bytes`: the next `n` bytes. -/
  fillBytes : σ → Nat → ByteArray × σ

namespace Rng

/-- `next_u64_via_u32`: a 64-bit word from two 32-bit words, low word first. -/
@[inline] def next64Via32 (next : σ → UInt32 × σ) (s : σ) : UInt64 × σ :=
  let (x, s) := next s
  let (y, s) := next s
  (y.toUInt64 <<< 32 ||| x.toUInt64, s)

/-- Push the `k` low bytes of `x`, least significant first. -/
@[inline] def pushBytes (b : ByteArray) (x : UInt64) (k : Nat) : ByteArray :=
  (List.range k).foldl (fun b i => b.push (x >>> (8 * i).toUInt64).toUInt8) b

/-- `fill_bytes_via_next_word` with 32-bit words: little endian words, the last one truncated. -/
def fillBytesVia32 (next : σ → UInt32 × σ) (s : σ) (n : Nat) : ByteArray × σ :=
  loop s n (.emptyWithCapacity n)
where
  /-- Fill `n` more bytes. -/
  loop (s : σ) (n : Nat) (b : ByteArray) : ByteArray × σ :=
    if n = 0 then (b, s) else
    let (x, s) := next s
    loop s (n - min n 4) (pushBytes b x.toUInt64 (min n 4))
  termination_by n
  decreasing_by lia

/-- `fill_bytes_via_next_word` with 64-bit words: little endian words, the last one truncated. -/
def fillBytesVia64 (next : σ → UInt64 × σ) (s : σ) (n : Nat) : ByteArray × σ :=
  loop s n (.emptyWithCapacity n)
where
  /-- Fill `n` more bytes. -/
  loop (s : σ) (n : Nat) (b : ByteArray) : ByteArray × σ :=
    if n = 0 then (b, s) else
    let (x, s) := next s
    loop s (n - min n 8) (pushBytes b x (min n 8))
  termination_by n
  decreasing_by lia

/-- The little endian 32-bit word at the byte `i` of `b`, zero beyond its end. -/
def readU32 (b : ByteArray) (i : Nat) : UInt32 :=
  (List.range 4).foldr (fun j w => w <<< 8 ||| (b.get! (i + j)).toUInt32) 0

/-- The little endian 64-bit word at the byte `i` of `b`, zero beyond its end. -/
def readU64 (b : ByteArray) (i : Nat) : UInt64 :=
  (List.range 8).foldr (fun j w => w <<< 8 ||| (b.get! (i + j)).toUInt64) 0

/-- One output of the PCG32 generator of `seed_from_u64`, which steps first. -/
@[inline] def pcg32 (state : UInt64) : UInt32 × UInt64 :=
  let state := state * 0x5851F42D4C957F2D + 0xA17654E46FBE17F3
  let x := ((state >>> 18 ^^^ state) >>> 27).toUInt32
  let rot := (state >>> 59).toUInt32
  (x >>> rot ||| x <<< ((32 - rot) % 32), state)

/-- `SeedableRng::seed_from_u64(state)`, by default: the seed of `size` bytes made of the little
endian outputs of PCG32 from `state`, the last one truncated. -/
def seedFromU64 (state : UInt64) (size : Nat) : ByteArray :=
  (fillBytesVia32 pcg32 state size).1

end Rng

end Random.Rust
