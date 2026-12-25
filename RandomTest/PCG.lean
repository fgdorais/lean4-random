import Random.Engine.PCG.Fast

open Random Random.PCG

/-! Sample outputs of `pcg32` are those of the reference `pcg32-demo`; the others were generated
with Rust's `rand_pcg` 0.10, as in `Pcg64::new(42, 54)` and `Pcg64Mcg::new(42)`. -/

/-- The natural number values of the first `n` outputs of an engine. -/
private def take [Engine σ α] (s : σ) : Nat → List Nat
  | 0 => []
  | n+1 => let (x, s) := Engine.next s; Engine.toNat σ x :: take s n

#guard take (State.seed (cfg := pcg32) 42 54) 6 ==
  [0xa15c02b7, 0x7b47f409, 0xba1d3330, 0x83d2f293, 0xbfa4784b, 0xcbed606e]
#guard take (State.seed (cfg := pcg64) 42 54) 4 == [9705778491962043240, 1370407407632858425,
  11774395822783136600, 17944889938176486912]
#guard take (State.seed (cfg := pcg64_dxsm) 42 54) 4 == [17331114245835578256,
  10267467544499227306, 9726600296081716989, 10165951391103677450]
#guard take (State.seedMCG (cfg := pcg64_mcg) 42) 4 == [7184547247844913162,
  4046858236687002404, 12104978356884820174, 15498338131123926839]

#guard take ((State.seed (cfg := pcg32) 42 54).advance 1000000) 1 == [294749593]
#guard take ((State.seed (cfg := pcg64) 42 54).advance 1000000) 1 == [4573837848810901297]
#guard take ((State.seed (cfg := pcg64_dxsm) 42 54).advance 1000000) 1 == [14814657458361268180]
#guard take ((State.seedMCG (cfg := pcg64_mcg) 42).advance 1000000) 1 == [2248531213237154698]

/-! The fast versions. -/

#guard take (PCG32.seed 42 54) 6 ==
  [0xa15c02b7, 0x7b47f409, 0xba1d3330, 0x83d2f293, 0xbfa4784b, 0xcbed606e]
#guard take (PCG64.seed (.ofNat 42) (.ofNat 54)) 4 == [9705778491962043240, 1370407407632858425,
  11774395822783136600, 17944889938176486912]
#guard take (PCG64DXSM.seed (.ofNat 42) (.ofNat 54)) 4 == [17331114245835578256,
  10267467544499227306, 9726600296081716989, 10165951391103677450]
#guard take (PCG64.seedMCG (.ofNat 42)) 4 == [7184547247844913162, 4046858236687002404,
  12104978356884820174, 15498338131123926839]

#guard take ((PCG32.seed 42 54).advance 1000000) 1 == [294749593]
#guard take ((PCG64.seed (.ofNat 42) (.ofNat 54)).advance 1000000) 1 == [4573837848810901297]
#guard take ((PCG64DXSM.seed (.ofNat 42) (.ofNat 54)).advance 1000000) 1 ==
  [14814657458361268180]
#guard take ((PCG64.seedMCG (.ofNat 42)).advance 1000000) 1 == [2248531213237154698]
#guard take ((PCG64.seed (.ofNat 42) (.ofNat 54)).update 1000) 1 ==
  take ((PCG64.seed (.ofNat 42) (.ofNat 54)).advance 1000) 1
