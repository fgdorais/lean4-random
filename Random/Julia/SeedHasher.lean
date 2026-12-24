/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public section

/-! # Julia's seed hashing

Julia seeds its generators by hashing the seed with SHA-256, in `Random.SeedHasher`. This has
SHA-256 (FIPS 180-4) and `hashSeed`, which gives the bytes that Julia's `hash_seed` feeds to
SHA-256 for an integer, an array of 32-bit or 64-bit words, or a string, so that `seedBytes seed`
is the 32 bytes that `SeedHasher(seed)` gives first.

This follows `stdlib/Random/src/RNGs.jl` of Julia 1.11 and later.
-/

namespace Random.Julia

/-- The round constants of SHA-256. -/
def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- Rotate right. -/
@[inline] private def rotr (x : UInt32) (k : UInt32) : UInt32 := x >>> k ||| x <<< (32 - k)

/-- The compression function of SHA-256 on the 64 bytes of `b` at `i`. -/
def sha256Block (h : Array UInt32) (b : ByteArray) (i : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.emptyWithCapacity 64
  for t in [0:16] do
    let j := i + 4 * t
    w := w.push (b[j]!.toUInt32 <<< 24 ||| b[j+1]!.toUInt32 <<< 16 ||| b[j+2]!.toUInt32 <<< 8 |||
      b[j+3]!.toUInt32)
  for t in [16:64] do
    let x := w[t-15]!
    let y := w[t-2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ x >>> 3
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ y >>> 10
    w := w.push (w[t-16]! + s0 + w[t-7]! + s1)
  let mut a := h[0]!; let mut b' := h[1]!; let mut c := h[2]!; let mut d := h[3]!
  let mut e := h[4]!; let mut f := h[5]!; let mut g := h[6]!; let mut k := h[7]!
  for t in [0:64] do
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := e &&& f ^^^ ~~~e &&& g
    let t1 := k + s1 + ch + sha256K[t]! + w[t]!
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := a &&& b' ^^^ a &&& c ^^^ b' &&& c
    let t2 := s0 + maj
    k := g; g := f; f := e; e := d + t1; d := c; c := b'; b' := a; a := t1 + t2
  return #[h[0]! + a, h[1]! + b', h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g,
    h[7]! + k]

/-- The SHA-256 digest of `m`. -/
def sha256 (m : ByteArray) : ByteArray := Id.run do
  let n := m.size
  let mut b := m.push 0x80
  while b.size % 64 != 56 do
    b := b.push 0
  for i in [0:8] do
    b := b.push (8 * n >>> (56 - 8 * i)).toUInt8
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f,
    0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for i in [0:b.size / 64] do
    h := sha256Block h b (64 * i)
  let mut d := ByteArray.emptyWithCapacity 32
  for x in h do
    for k in [0:4] do
      d := d.push (x >>> (24 - 8 * k).toUInt32).toUInt8
  return d

/-- A seed of Julia's `Random.seed!`: an integer, an array of 32-bit or 64-bit words, or a
string. -/
inductive Seed where
  /-- An integer. -/
  | int (n : Int)
  /-- An array of 32-bit words, as `UInt32[...]`. -/
  | words32 (a : Array UInt32)
  /-- An array of 64-bit words, as `UInt64[...]`. -/
  | words64 (a : Array UInt64)
  /-- A string. -/
  | string (s : String)

instance : OfNat Seed n := ⟨.int n⟩
instance : Coe Int Seed := ⟨.int⟩
instance : Coe String Seed := ⟨.string⟩

/-- Push the `k` low bytes of `x`, least significant first. -/
private def pushLE (b : ByteArray) (x : Nat) (k : Nat) : ByteArray :=
  (List.range k).foldl (fun b i => b.push (x >>> (8 * i)).toUInt8) b

/-- `hash_seed(seed, ctx)`: the bytes that Julia feeds to SHA-256 for `seed`. An integer gives its
32-bit words, least significant first, of `n` or of `~n` followed by the byte `1` if negative; an
array gives its elements as 64-bit words followed by the byte `0x10`; a string gives its UTF-8
bytes, then `4 - size % 4` bytes of that value, then the byte `5`. -/
def hashSeed : Seed → ByteArray
  | .int n =>
    let m := if n < 0 then (-n - 1).toNat else n.toNat
    let b := words m .empty
    if n < 0 then b.push 1 else b
  | .words32 a => (a.foldl (fun b x => pushLE b x.toNat 8) .empty).push 0x10
  | .words64 a => (a.foldl (fun b x => pushLE b x.toNat 8) .empty).push 0x10
  | .string s =>
    let u := s.toUTF8
    let pad := 4 - u.size % 4
    ((List.range pad).foldl (fun b _ => b.push pad.toUInt8) u).push 5
where
  /-- The 32-bit words of `m`, least significant first, at least one. -/
  words (m : Nat) (b : ByteArray) : ByteArray :=
    let b := pushLE b m 4
    if h : m < 2 ^ 32 then b else words (m / 2 ^ 32) b
  termination_by m
  decreasing_by lia

/-- `SeedHasher(seed)`: the first 32 bytes, the SHA-256 digest of `hashSeed seed`. -/
def seedBytes (seed : Seed) : ByteArray := sha256 (hashSeed seed)

end Random.Julia
