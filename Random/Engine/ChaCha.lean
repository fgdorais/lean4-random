/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Random.Engine

public section

/-! # ChaCha generators

**Not for cryptographic uses**, although ChaCha is a cipher: this implementation exists to reproduce
the random numbers of other libraries, and has not been reviewed for security.

The ChaCha stream cipher of Bernstein as a counter-based generator: its output is the key stream
for a 256-bit key, as 32-bit words. This uses the original layout of the cipher's input, with a
64-bit block counter and a 64-bit stream number (the nonce), as in Rust's `rand_chacha` and
`chacha20`. `ChaCha 8`, `ChaCha 12` and `ChaCha 20` have 8, 12 and 20 rounds.

`ChaCha.block` computes any block of the key stream directly from the key, the stream and the
counter, and `ChaCha.wordPos` and `ChaCha.setWordPos` give and set the position in the key
stream.

ChaCha12 is Rust's `StdRng`.

Sample usage:
```
import Random.Engine.ChaCha

open Random

#eval (ChaCha.ofKey (rounds := 20) (.replicate 8 0)).next.1 -- 2917185654
```

### References:

- Bernstein, Daniel J. (2008), [**ChaCha, a variant of Salsa20**](
  https://cr.yp.to/chacha/chacha-20080128.pdf), Workshop Record of SASC 2008.
-/

namespace Random

/-- ChaCha generator state with `rounds` rounds: the key, the stream, the counter of the next block
to compute, the current block and the index of the next word in it. -/
structure ChaCha (rounds : Nat) where
  /-- The key: eight 32-bit words. -/
  key : Vector UInt32 8
  /-- The stream number. -/
  stream : UInt64 := 0
  /-- The counter of the next block to compute. -/
  counter : UInt64 := 0
  /-- The current block. -/
  buffer : Vector UInt32 16 := .replicate 16 0
  /-- The index of the next word in `buffer`, `16` when it is used up. -/
  index : Nat := 16

namespace ChaCha

/-- The quarter round on the words `a`, `b`, `c` and `d` of `x`. -/
@[inline] def quarterRound (x : Vector UInt32 16) (a b c d : Fin 16) : Vector UInt32 16 :=
  let rotl (v : UInt32) (k : UInt32) : UInt32 := v <<< k ||| v >>> (32 - k)
  let xa := x[a] + x[b]; let xd := rotl (x[d] ^^^ xa) 16
  let xc := x[c] + xd; let xb := rotl (x[b] ^^^ xc) 12
  let xa := xa + xb; let xd := rotl (xd ^^^ xa) 8
  let xc := xc + xd; let xb := rotl (xb ^^^ xc) 7
  ((((x.set a xa).set b xb).set c xc).set d xd)

/-- The block function: the 16 words of the block `counter` of `stream` with the key `key`, after
`rounds` rounds (rounded down to an even number). -/
def block (rounds : Nat) (key : Vector UInt32 8) (stream counter : UInt64) : Vector UInt32 16 :=
  let input := (#v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] : Vector UInt32 4) ++ key ++
    #v[counter.toUInt32, (counter >>> 32).toUInt32, stream.toUInt32, (stream >>> 32).toUInt32]
  let x := loop input (rounds / 2)
  Vector.ofFn fun i => x[i] + input[i]
where
  /-- `n` double rounds. -/
  loop (x : Vector UInt32 16) : Nat → Vector UInt32 16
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

variable {rounds : Nat}

/-- The generator with key `key` at the start of stream `stream`. -/
def ofKey (key : Vector UInt32 8) (stream : UInt64 := 0) : ChaCha rounds := { key, stream }

/-- Compute the next block. -/
def refill (s : ChaCha rounds) : ChaCha rounds :=
  { s with buffer := block rounds s.key s.stream s.counter, counter := s.counter + 1, index := 0 }

/-- The next word of the key stream and the next state. -/
@[inline] def next (s : ChaCha rounds) : UInt32 × ChaCha rounds :=
  let s := if s.index ≥ 16 then s.refill else s
  (s.buffer[s.index]!, { s with index := s.index + 1 })

/-- The position of the next word in the key stream, modulo `2 ^ 68`. -/
def wordPos (s : ChaCha rounds) : Nat :=
  if s.index ≥ 16 then 16 * s.counter.toNat
  else (16 * (s.counter.toNat + 2 ^ 64 - 1) + s.index) % 2 ^ 68

/-- Move to the position `pos` in the key stream, modulo `2 ^ 68`. -/
def setWordPos (s : ChaCha rounds) (pos : Nat) : ChaCha rounds :=
  let s := { s with counter := (pos / 16).toUInt64, index := 16 }
  if pos % 16 = 0 then s else { s.refill with index := pos % 16 }

/-- Switch to the start of stream `stream`. -/
def setStream (s : ChaCha rounds) (stream : UInt64) : ChaCha rounds :=
  { s with stream, counter := 0, index := 16 }

instance : Std.Stream (ChaCha rounds) UInt32 where
  next? s := s.next

instance : Engine (ChaCha rounds) UInt32 where
  next := next
  toNat := UInt32.toNat
  min := 0
  max := 0xffffffff

end ChaCha

/-- ChaCha with 8 rounds. -/
abbrev ChaCha8 := ChaCha 8

/-- ChaCha with 12 rounds, Rust's `StdRng`. -/
abbrev ChaCha12 := ChaCha 12

/-- ChaCha with 20 rounds. -/
abbrev ChaCha20 := ChaCha 20

end Random
