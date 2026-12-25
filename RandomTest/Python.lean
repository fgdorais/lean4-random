import Random.Compat.Python

open Random.MersenneTwister Random.Python

/-! The reference `init_by_array` test of MT19937 (`mt19937ar.out`). -/

#guard ((MT19937.initByArray #[0x123, 0x234, 0x345, 0x456]).fill 5).1 ==
  #[1067595299, 955945823, 477289528, 4107218783, 4228976476]

/-! Sample outputs were generated with CPython 3.13, as in
```python
import random, struct
bits = lambda x: struct.unpack('<Q', struct.pack('<d', x))[0]
r = random.Random(42)
print([bits(r.random()) for _ in range(3)])
```
-/

/-- The first `n` outputs of `f`, from `s`. -/
private def take (f : Random → α × Random) (s : Random) : Nat → List α
  | 0 => []
  | n+1 => let (x, s) := f s; x :: take f s n

/-- The first `n` outputs of `f`, from `s`, and the final state. -/
private def take' (f : Random → α × Random) (s : Random) : Nat → List α × Random
  | 0 => ([], s)
  | n+1 => let (x, s) := f s; let (xs, s) := take' f s n; (x :: xs, s)

#guard (take Random.random (.seed 42) 3).map Float.toBits ==
  [4603934664127807685, 4582866080794091616, 4598626107660798428]
#guard take (·.getrandbits 32) (.seed (2 ^ 100 + 12345)) 3 == [1910715478, 278772827, 1297592944]
#guard (Random.seedString "hello").random.1.toBits == 0x3fd6a441bebd6e04
#guard (Random.seedBytes ⟨#[0x00, 0xff, 0x61, 0x62]⟩).random.1.toBits == 0x3fd07d7a3ce2a754
#guard take (·.randint 1 6) (.seed (-7)) 10 == [3, 2, 4, 6, 1, 1, 5, 1, 3, 5]
#guard ((Random.seed 42).shuffle (Array.range 10)).1 == #[7, 3, 2, 8, 5, 6, 9, 4, 0, 1]
#guard
  let (x, s) := (Random.seed 42).sample (Array.range 1000) 5
  let (y, _) := s.sample (Array.range 20) 5
  x == #[654, 114, 25, 759, 281] && y == #[7, 19, 4, 3, 2]
#guard
  let (x, s) := (Random.seed 42).randrange 50 (-11) (-3)
  let (y, _) := s.randrange 0 (10 ^ 20)
  x == -10 && y == 92695087340805173631
#guard
  let s := Random.seed 42
  (take (·.gauss) s 3).map Float.toBits ==
    [13817731458382070033, 13818769565865503612, 13816057610680765542]
/-- The generator after `n` calls of `gauss`. -/
private def afterGauss (s : Random) : Nat → Random
  | 0 => s
  | n+1 => afterGauss s.gauss.2 n

#guard
  let (x, s) := (afterGauss (.seed 42) 3).normalvariate
  let (y, s) := s.normalvariate
  let (z, s) := take' (·.choice #['a', 'b', 'c', 'd', 'e', 'f', 'g']) s 5
  let (w, s) := s.choicesWeights (Array.range 4) #[1, 2.5, 0, 7] 6
  let (b, _) := s.randbytes 5
  [x.toBits, y.toBits] == [4608329872624187042, 13817514159093500413] &&
    z == ['b', 'b', 'e', 'e', 'a'] && w == #[3, 3, 3, 3, 3, 1] && b.toList == [75, 119, 138, 222, 1]
