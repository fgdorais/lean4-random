import Random.Engine.Xoshiro.PlusPlus

open Random Random.Xoshiro

/-! Sample outputs were generated with the reference implementations of Blackman and Vigna, from
the state `1, 2, 3, 4`. -/

/-- The natural number values of the first `n` outputs of an engine. -/
private def take [Engine σ α] (s : σ) : Nat → List Nat
  | 0 => []
  | n+1 => let (x, s) := Engine.next s; Engine.toNat σ x :: take s n

/-- The generic state `1, 2, 3, 4`. -/
private def s1234 {cfg : Config} : State cfg := .ofVector #v[1, 2, 3, 4]

#guard take (s1234 (cfg := xoshiro256pp)) 4 == [41943041, 58720359, 3588806011781223,
  3591011842654386]
#guard take (s1234 (cfg := xoshiro256ss)) 4 == [11520, 0, 1509978240, 1215971899390074240]
#guard take (s1234 (cfg := xoshiro256p)) 4 == [5, 211106232532999, 211106635186183,
  9223759065350669058]
#guard take (s1234 (cfg := xoshiro128pp)) 4 == [641, 1573767, 3222811527, 3517856514]
#guard take (s1234 (cfg := xoshiro128ss)) 4 == [11520, 0, 5927040, 70819200]
#guard take (s1234 (cfg := xoshiro128p)) 4 == [5, 12295, 25178119, 27286542]

#guard take ((s1234 (cfg := xoshiro256pp)).update 1000) 1 == [3701173017321493756]
#guard take ((s1234 (cfg := xoshiro256ss)).update 1000) 1 == [3067761616919423670]
#guard take ((s1234 (cfg := xoshiro128pp)).update 1000) 1 == [707417065]

#guard take (s1234 (cfg := xoshiro256pp)).jump 1 == [17043750140134683703]
#guard take (s1234 (cfg := xoshiro256pp)).longJump 1 == [13097851138432240629]
#guard take (s1234 (cfg := xoshiro256ss)).jump 1 == [13534147089533256664]
#guard take (s1234 (cfg := xoshiro256p)).longJump 1 == [4237864540600467441]
#guard take (s1234 (cfg := xoshiro128pp)).jump 1 == [3129740764]
#guard take (s1234 (cfg := xoshiro128pp)).longJump 1 == [2580293941]
#guard take (s1234 (cfg := xoshiro128ss)).longJump 1 == [4148901660]

/-! The fast versions. -/

#guard take (Xoshiro256PP.mk 1 2 3 4) 4 == [41943041, 58720359, 3588806011781223,
  3591011842654386]
#guard take ((Xoshiro256PP.mk 1 2 3 4).update 1000) 1 == [3701173017321493756]
#guard take (Xoshiro256PP.mk 1 2 3 4).jump 1 == [17043750140134683703]
#guard take (Xoshiro256PP.mk 1 2 3 4).longJump 1 == [13097851138432240629]
#guard take (Xoshiro128PP.mk 1 2 3 4) 4 == [641, 1573767, 3222811527, 3517856514]
#guard take ((Xoshiro128PP.mk 1 2 3 4).update 1000) 1 == [707417065]
#guard take (Xoshiro128PP.mk 1 2 3 4).jump 1 == [3129740764]
#guard take (Xoshiro128PP.mk 1 2 3 4).longJump 1 == [2580293941]
