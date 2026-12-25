import Random.Compat.R

open Random.R

/-! Sample outputs were generated with R 4.3.3, as in
```r
set.seed(42); sprintf("%a", runif(3))
```
Floating point outputs are compared through their bits. -/

/-- The first `n` outputs of `f`, from `s`, and the final state. -/
private def take (f : RNG → α × RNG) (s : RNG) : Nat → List α × RNG
  | 0 => ([], s)
  | n+1 => let (x, s) := f s; let (xs, s) := take f s n; (x :: xs, s)

#guard (take (·.runif) (.setSeed 42) 3).1.map Float.toBits ==
  [4606415059858489344, 4606615644509569024, 4598826251526864896]
#guard (take (·.rnorm) (.setSeed 42) 3).1.map Float.toBits ==
  [4608853067124357082, 13826633605348604675, 4600213159829851844]
#guard ((RNG.setSeed 42).sample 10).1 == #[1, 5, 10, 8, 2, 4, 6, 9, 7, 3]
#guard
  let (x, s) := (RNG.setSeed (-7)).sample 100 5
  let (y, _) := s.sample 6 8 (replace := true)
  x == #[22, 53, 55, 85, 82] && y == #[4, 1, 1, 3, 6, 1, 4, 1]

/-! `sample(1e9, 3)` draws numbers until they are new instead of taking them from a list. -/

#guard
  let (x, s) := (RNG.setSeed 9).sample 1000000000 3
  let (y, _) := s.sample 30000000 3
  x == #[951715381, 889534267, 831988307] && y == #[155276, 19922427, 1901100]

#guard [1e-300, 0.3, 0.999999].map (RNG.qnorm · |>.toBits) ==
  [13853782769448305262, 13826270636307301882, 4617037898413868529]
