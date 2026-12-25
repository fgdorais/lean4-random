import Random.Engine.MersenneTwister

open Random.MersenneTwister

/-- The first `n` outputs of a generator. -/
private def take (s : State cfg) : Nat → List (BitVec cfg.wordSize)
  | 0 => []
  | n+1 => let (x, s) := s.next; x :: take s n

#guard take (mt19937.init 4357) 5 ==
  [4293858116, 699692587, 1213834231, 4068197670, 994957275]

/- Sample output was generated using `numpy`'s implementation of MT19937:
```python
from numpy.random import MT19937

mt = MT19937()
mt._legacy_seeding(4357)
print(mt.random_raw(5))
```
-/

/-! The C++ standard specifies the 10000th output of `std::mt19937` and `std::mt19937_64` when seeded
with their default seed 5489. -/

#guard ((mt19937.init 5489).update 9999).next.1 == 4123659995
#guard ((mt19937_64.init 5489).update 9999).next.1 == 9981545732273789042

#guard (mt19937.init 5489).next.1 == 3499211612

/-! The default seeds are `5489`, as for `std::mt19937` and `std::mt19937_64`. -/

#guard mt19937.init.next.1 == 3499211612
#guard mt19937_64.init.next.1 == 14514284786278117030
