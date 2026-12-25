import Random.Compat.Glibc

open Random.Glibc

/-! Sample outputs were generated with glibc 2.39, as in
```c
srand(42); printf("%d\n", rand());
srand48(42); printf("%f\n", drand48());
```
Floating point outputs are compared through their bits. -/

/-- The first `n` outputs of `f`, from `s`, and the final state. -/
private def take (f : α → β × α) (s : α) : Nat → List β × α
  | 0 => ([], s)
  | n+1 => let (x, s) := f s; let (xs, s) := take f s n; (x :: xs, s)

/-! `srand(0)` is the same as `srand(1)`, which is also the state before any call to `srand`. -/

#guard (take Rand.rand Rand.init 5).1 == [1804289383, 846930886, 1681692777, 1714636915, 1957747793]
#guard (take Rand.rand (.srand 0) 5).1 ==
  [1804289383, 846930886, 1681692777, 1714636915, 1957747793]
#guard (take Rand.rand (.srand 42) 5).1 == [71876166, 708592740, 1483128881, 907283241, 442951012]
#guard (take Rand.rand (.srand 4000000000) 5).1 ==
  [1111130805, 1380198982, 1306113867, 1557021840, 1956528986]

#guard
  let (a, s) := (Drand48.srand48 42).drand48
  let (b, s) := s.lrand48
  let (c, _) := s.mrand48
  a.toBits == 4604881304570961952 && b == 735945821 && c == 477107655

/-! `srand48` keeps the low 32 bits of the seed. -/

#guard
  let (a, s) := (Drand48.srand48 0x1234567890).drand48
  let (b, s) := s.lrand48
  let (c, _) := s.mrand48
  a.toBits == 4595025170643058816 && b == 118707016 && c == 1404915173
