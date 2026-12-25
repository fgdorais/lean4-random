import Random.Engine.MersenneTwister.MT19937

open Random.MersenneTwister

/-! The C++ standard specifies the 10000th output of `std::mt19937` and `std::mt19937_64` when seeded
with their default seed 5489. -/

#guard ((MT19937.init 5489).update 9999).next.1 == 4123659995
#guard ((MT19937_64.init 5489).update 9999).next.1 == 9981545732273789042

/-! First outputs of `std::mt19937` and `std::mt19937_64` with seed 5489, and of NumPy's legacy
seeding with seed 4357 (see `RandomTest.MersenneTwister`). -/

#guard (MT19937.init 5489).next.1 == 3499211612
#guard (MT19937_64.init 5489).next.1 == 14514284786278117030
#guard (MT19937.init 4357).next.1 == 4293858116

/-! The default seeds are `5489`, as for `std::mt19937` and `std::mt19937_64`. -/

#guard (MT19937.init).next.1 == 3499211612
#guard (MT19937_64.init).next.1 == 14514284786278117030

/-! Agreement with the generic implementation. -/

/-- The first `n` outputs of a generator, with the final state. -/
private def take [Std.Stream σ α] (s : σ) : Nat → List α × σ
  | 0 => ([], s)
  | n+1 => match Std.Stream.next? s with
    | some (x, s) => let (xs, s) := take s n; (x :: xs, s)
    | none => ([], s)

#guard (MT19937.init 42).toState.data == (mt19937.init 42).data
#guard (MT19937_64.init 42).toState.data == (mt19937_64.init 42).data

#guard
  let (xs, s) := take (MT19937.init 42) 1000
  let (ys, t) := take (mt19937.init 42) 1000
  xs.map UInt32.toBitVec == ys && s.toState.data == t.data && s.index == t.index

#guard
  let (xs, s) := take (MT19937_64.init 42) 1000
  let (ys, t) := take (mt19937_64.init 42) 1000
  xs.map UInt64.toBitVec == ys && s.toState.data == t.data && s.index == t.index

#guard
  let s := (mt19937.init 7).update 700
  (MT19937.ofState s).toState.data == s.data && ((MT19937.ofState s).next.1).toBitVec == s.next.1

#guard
  let s := (mt19937_64.init 7).update 400
  (MT19937_64.ofState s).toState.data == s.data &&
    ((MT19937_64.ofState s).next.1).toBitVec == s.next.1

/-! Bulk generation with `fill` agrees with `next`, including across block boundaries and from a
state in the middle of a block. -/

#guard
  let (xs, s) := (MT19937.init 42).fill 2000
  let (ys, t) := take (MT19937.init 42) 2000
  xs.toList == ys && s.data == t.data && s.index == t.index

#guard
  let s₀ := (MT19937.init 42).update 100
  let (xs, s) := s₀.fill 1500 #[7]
  let (ys, t) := take s₀ 1500
  xs.toList == 7 :: ys && s.data == t.data && s.index == t.index

#guard
  let (xs, s) := (MT19937_64.init 42).fill 1000
  let (ys, t) := take (MT19937_64.init 42) 1000
  xs.toList == ys && s.data == t.data && s.index == t.index

#guard
  let s₀ := (MT19937_64.init 42).update 50
  let (xs, s) := s₀.fill 800 #[7]
  let (ys, t) := take s₀ 800
  xs.toList == 7 :: ys && s.data == t.data && s.index == t.index
