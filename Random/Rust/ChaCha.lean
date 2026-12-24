/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Rust.Rng

public section

/-! # Rust's ChaCha generators and `StdRng`

`Random.Rust.ChaChaRng` reproduces the generators `ChaCha8Rng`, `ChaCha12Rng` and `ChaCha20Rng` of
the Rust crates `chacha20` and `rand_chacha`, and `StdRng` is `rand::rngs::StdRng`, which is
`ChaCha12Rng`: from the same seed, `nextU32`, `nextU64` and `fillBytes` give the same values as
Rust.

The generator is the ChaCha stream cipher of Bernstein with a 256-bit key (the seed), a 64-bit
block counter and a 64-bit stream number. Its output is the key stream, as 32-bit words; 64-bit
words are two 32-bit words, low word first. Like Rust, it computes four blocks at a time, which
matters only for `wordPos`, which is the position of the next word in the key stream.

This follows `chacha20` 0.10, which `rand` 0.10 uses for `StdRng`, and `rand_chacha` 0.10, which
gives the same values.

Sample usage:
```
import Random.Rust.ChaCha

open Random.Rust

#eval (StdRng.seedFromU64 42).nextU32.1 -- 572990626
```
-/

namespace Random.Rust

/-- A ChaCha generator: the number of rounds, the key, the stream, the counter of the next block
to compute, the last four blocks and the index of the next word in them. -/
structure ChaChaRng where
  /-- The number of rounds: `8`, `12` or `20`. -/
  rounds : Nat
  /-- The key: eight 32-bit words. -/
  key : Array UInt32
  /-- The stream. -/
  stream : UInt64 := 0
  /-- The counter of the next block to compute. -/
  counter : UInt64 := 0
  /-- The last four blocks computed. -/
  buffer : Array UInt32 := #[]
  /-- The index of the next word in `buffer`, `64` when it is used up. -/
  index : Nat := 64

/-- `rand::rngs::StdRng`, which is `ChaCha12Rng`. -/
abbrev StdRng := ChaChaRng

namespace ChaChaRng

/-- The quarter round on the words `a`, `b`, `c` and `d` of `x`. -/
@[inline] def quarterRound (x : Array UInt32) (a b c d : Nat) : Array UInt32 :=
  let rotl (v : UInt32) (k : UInt32) : UInt32 := v <<< k ||| v >>> (32 - k)
  let xa := x[a]! + x[b]!; let xd := rotl (x[d]! ^^^ xa) 16
  let xc := x[c]! + xd; let xb := rotl (x[b]! ^^^ xc) 12
  let xa := xa + xb; let xd := rotl (xd ^^^ xa) 8
  let xc := xc + xd; let xb := rotl (xb ^^^ xc) 7
  ((((x.set! a xa).set! b xb).set! c xc).set! d xd)

/-- The block function: the 16 words of the block `counter` of `stream` with the key `key`. -/
def block (rounds : Nat) (key : Array UInt32) (stream counter : UInt64) : Array UInt32 :=
  let input := (#[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] : Array UInt32) ++ key ++
    #[counter.toUInt32, (counter >>> 32).toUInt32, stream.toUInt32, (stream >>> 32).toUInt32]
  let x := loop input (rounds / 2)
  (Array.range 16).map fun i => x[i]! + input[i]!
where
  /-- `n` double rounds. -/
  loop (x : Array UInt32) : Nat → Array UInt32
    | 0 => x
    | n+1 =>
      let x := quarterRound x 0 4 8 12
      let x := quarterRound x 1 5 9 13
      let x := quarterRound x 2 6 10 14
      let x := quarterRound x 3 7 11 15
      let x := quarterRound x 0 5 10 15
      let x := quarterRound x 1 6 11 12
      let x := quarterRound x 2 7 8 13
      let x := quarterRound x 3 4 9 14
      loop x n

/-- Compute the next four blocks. -/
def refill (s : ChaChaRng) : ChaChaRng :=
  let buffer := (List.range 4).foldl (init := Array.emptyWithCapacity 64) fun b i =>
    b ++ block s.rounds s.key s.stream (s.counter + i.toUInt64)
  { s with buffer, counter := s.counter + 4, index := 0 }

/-- `from_seed(seed)`: the generator with `rounds` rounds and the key of the 32 bytes of `seed`, on
stream `0`. -/
def fromSeed (rounds : Nat) (seed : ByteArray) : ChaChaRng :=
  { rounds, key := (Array.range 8).map (Rng.readU32 seed <| 4 * ·) }

/-- `seed_from_u64(n)`: the generator with `rounds` rounds seeded with `Rng.seedFromU64 n 32`. -/
def seedFromU64 (rounds : Nat) (n : UInt64) : ChaChaRng := fromSeed rounds (Rng.seedFromU64 n 32)

/-- `next_u32`. -/
def nextU32 (s : ChaChaRng) : UInt32 × ChaChaRng :=
  let s := if s.index ≥ 64 then s.refill else s
  (s.buffer[s.index]!, { s with index := s.index + 1 })

/-- `next_u64`: two words, low word first. -/
def nextU64 (s : ChaChaRng) : UInt64 × ChaChaRng :=
  let (lo, s) := s.nextU32
  let (hi, s) := s.nextU32
  (hi.toUInt64 <<< 32 ||| lo.toUInt64, s)

/-- `fill_bytes`: little endian words, the last one truncated. -/
def fillBytes (s : ChaChaRng) (n : Nat) : ByteArray × ChaChaRng := Rng.fillBytesVia32 nextU32 s n

instance : Rng ChaChaRng where
  nextU32 := nextU32
  nextU64 := nextU64
  fillBytes := fillBytes

/-- `get_word_pos()`: the position of the next word in the key stream of the stream. -/
def wordPos (s : ChaChaRng) : Nat :=
  if s.index ≥ 64 then 16 * s.counter.toNat
  else (16 * (s.counter.toNat + 2 ^ 64 - 4) + s.index) % 2 ^ 68

/-- `set_word_pos(pos)`: move to the position `pos` in the key stream. -/
def setWordPos (s : ChaChaRng) (pos : Nat) : ChaChaRng :=
  let s := { s with counter := (pos / 16).toUInt64, index := 64 }
  if pos % 16 = 0 then s else { s.refill with index := pos % 16 }

/-- `set_stream(stream)`: switch to the stream `stream`. As in `rand_chacha`, this keeps the
position in the key stream; with `keepPos := false`, this moves to the start of the stream, as in
the `chacha20` crate. -/
def setStream (s : ChaChaRng) (stream : UInt64) (keepPos : Bool := true) : ChaChaRng :=
  if keepPos then { s with stream }.setWordPos s.wordPos
  else { s with stream, counter := 0, index := 64 }

end ChaChaRng

namespace StdRng

/-- `StdRng::from_seed(seed)`: `ChaCha12Rng::from_seed(seed)`. -/
def fromSeed (seed : ByteArray) : StdRng := ChaChaRng.fromSeed 12 seed

/-- `StdRng::seed_from_u64(n)`: `ChaCha12Rng::seed_from_u64(n)`. -/
def seedFromU64 (n : UInt64) : StdRng := ChaChaRng.seedFromU64 12 n

end StdRng

end Random.Rust
