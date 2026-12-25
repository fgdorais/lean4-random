import Random.Compat.NumPy.RandomState

open Random.NumPy
open Random (SeedSequence)

/-! Sample outputs were generated with NumPy 2.5, as in
```python
import numpy as np, struct
bits = lambda x: struct.unpack('<Q', struct.pack('<d', x))[0]
g = np.random.default_rng(42)
print([bits(g.random()) for _ in range(5)])
print([g.integers(0, 10) for _ in range(5)])
```
Floats are compared by their bits. The ziggurat samplers of normal and exponential deviates call
`exp` and `log1p` in their rare slow cases, and the legacy samplers call `log`; these samples were
checked with glibc, as NumPy on Linux.
-/

/-- The first `n` outputs of `f`, from `s`, and the final state. -/
private def take (f : σ → α × σ) (s : σ) : Nat → List α × σ
  | 0 => ([], s)
  | n+1 => let (x, s) := f s; let (xs, s) := take f s n; (x :: xs, s)

/-! `SeedSequence` -/

#guard (SeedSequence.ofNat 42).generateState 6 == #[3444837047, 2669555309, 2046530742, 3581440988,
  1691623607, 2099784219]
#guard (SeedSequence.ofNat 42).generateState64 3 ==
  #[11465652750463011511, 15382171918060459190, 9018504550953525431]
#guard (SeedSequence.ofNat (2 ^ 100 + 7)).generateState 6 == #[1523537530, 7724331, 1975607920,
  2869613165, 2234359096, 4020345359]
#guard (SeedSequence.ofNat 0).generateState 6 == #[2968811710, 3677149159, 745650761, 2884920346,
  2642120001, 549907821]
#guard
  let (c, _) := (SeedSequence.ofNat 42).spawn 2
  c[0]!.generateState 4 ++ c[1]!.generateState 4 ==
    #[2684470948, 3757501821, 1691896351, 1126406280, 4091952314, 31242083, 366899054, 1794014678]
#guard (SeedSequence.ofList [1, 2, 2 ^ 40]).generateState 5 == #[3165178147, 1546745188,
  2572316823, 646107796, 2324312865]
#guard (SeedSequence.ofNat 7 [3, 5]).generateState 5 == #[1656696003, 697581470, 874558966,
  753872752, 1843506285]
#guard (SeedSequence.ofNat 7 (poolSize := 8)).generateState 9 ==
  #[4073991759, 3860319326, 1691695900, 522132654, 3069485573, 2982616557, 3936096425, 3846322761,
      1529687222]

/-! Bit generators: `random_raw`, which gives 32-bit words for `MT19937`. -/

#guard (take PCG64.next64 (PCG64.new 0) 5).1 ==
  [11749869230777074271, 4976686463289251617, 755828109848996024, 304881062738325533,
      15002187965291974971]
#guard (take PCG64.next64 (PCG64.new 42) 5).1 ==
  [14276969152011380360, 8095878257575067585, 15838336090824644132, 12864169557245331597,
      1737265434024182251]
#guard (take PCG64.next64 (PCG64.new (2 ^ 100 + 7)) 5).1 ==
  [1204997375016922528, 1915797790937793275, 263536130769448583, 15025974763380272761,
      2795515482630672859]
#guard (take PCG64DXSM.next64 (PCG64DXSM.new 0) 5).1 ==
  [15672045205194312304, 10230625629676741203, 1393141542142426128, 6186804329743392408,
      11731200791580184074]
#guard (take PCG64DXSM.next64 (PCG64DXSM.new 42) 5).1 ==
  [12329818062196000797, 125530269004142706, 12137922674892001441, 6848431486601849532,
      3812337789277959813]
#guard (take PCG64DXSM.next64 (PCG64DXSM.new (2 ^ 100 + 7)) 5).1 ==
  [7861272277259033102, 806844877284732771, 17524676388737975911, 2158741775953758732,
      16370943163288437018]
#guard (take SFC64.next64 (SFC64.new 0) 5).1 ==
  [10490465040999277362, 4331856608414834465, 7312684695965765022, 1874867651408945186,
      7329937082660668956]
#guard (take SFC64.next64 (SFC64.new 42) 5).1 ==
  [9775594601838723485, 6977463094773878866, 17439770048677797496, 7768405669198076140,
      11828679036797625575]
#guard (take SFC64.next64 (SFC64.new (2 ^ 100 + 7)) 5).1 ==
  [15782165227776704993, 4157086081603120021, 4223608245505716484, 2584067931121943156,
      14751058846865976120]
#guard (take BitGenerator.next64 (Philox.new 0) 5).1 ==
  [259491006799949737, 4754966410622352325, 8698845897610382596, 1686395276220330909,
      18061843536446043542]
#guard (take BitGenerator.next64 (Philox.new 42) 5).1 ==
  [1587852024645073290, 2611271723512893552, 4982337093617253890, 16123152800351476682,
      3138981475030020977]
#guard (take BitGenerator.next64 (Philox.new (2 ^ 100 + 7)) 5).1 ==
  [15573633258962870868, 2787825237278565183, 10690956656261804022, 13928148259077439119,
      410872378109574337]
#guard (take BitGenerator.next32 (MT19937.new 0) 5).1 ==
  [2058676884, 2606108953, 1230491694, 2111045058, 95419988]
#guard (take BitGenerator.next32 (MT19937.new 42) 5).1 ==
  [2327846034, 3904886566, 2661450408, 1733955692, 246401338]
#guard (take BitGenerator.next32 (MT19937.new (2 ^ 100 + 7)) 5).1 ==
  [2236464650, 3072991050, 494860130, 2242681886, 3402534128]
#guard (take PCG64.next64 ((PCG64.new 42).advance 12345678901234567890123) 3).1 ==
  [17533091270755887012, 9545534833170025381, 7079180849867663957]
#guard (take PCG64.next64 ((PCG64.new 42).jumped 3) 3).1 ==
  [14188113475428123612, 12540018536737756633, 13519705702554442196]
#guard (take PCG64DXSM.next64 ((PCG64DXSM.new 42).advance 12345678901234567890123) 3).1 ==
  [15987810143825964819, 11391666521529341876, 4953402679366878989]
#guard (take PCG64DXSM.next64 ((PCG64DXSM.new 42).jumped 3) 3).1 ==
  [6779012181160038566, 9298966129022454859, 17833755464604659735]
#guard (take BitGenerator.next64 (Philox.ofKey (2 ^ 70 + 5) (2 ^ 64 - 1)) 5).1 ==
  [2545310797126803140, 17896399590947595106, 6814647502085677884, 3068750229026257062,
      8307011901672247691]

/-! `Generator`: `random` on each bit generator. -/

#guard (take Generator.random (Generator.mk (PCG64.new 42)) 5).1.map Float.toBits ==
  [0x3fe8c43f79a2db24, 0x3fdc16959869e47e, 0x3feb79a2584ddb42, 0x3fe650d6c1c2c011,
      0x3fb81c01b5339380]
#guard (take Generator.random (Generator.mk (PCG64DXSM.new 42)) 5).1.map Float.toBits ==
  [0x3fe5638a0671cc69, 0x3f7bdf91d548d180, 0x3fe50e520ba0831a, 0x3fd7c2a109c2e03a,
      0x3fca741282a6daf8]
#guard (take Generator.random (Generator.mk (SFC64.new 42)) 5).1.map Float.toBits ==
  [0x3fe0f53c6fe7da58, 0x3fd8353b6ddb5944, 0x3fee40d04eb37dfb, 0x3fdaf3baf307eba6,
      0x3fe484fd1d36cdd4]
#guard (take Generator.random (Generator.mk (MT19937.new 42)) 5).1.map Float.toBits ==
  [0x3fe1580393a2ff5c, 0x3fe3d450559d6841, 0x3fad5f92706ae7f0, 0x3fe9fb1d5d653065,
      0x3feb85e3e7458749]
#guard (take Generator.random (Generator.mk (Philox.new 42)) 5).1.map Float.toBits ==
  [0x3fb6092f00ecdab8, 0x3fc21e8ce6120108, 0x3fd149344c1a13be, 0x3febf81e4187896b,
      0x3fc5c7f3829fd918]

/-! `Generator`: one stream of calls, as in the script above, on `PCG64` and `MT19937`. -/

#guard Id.run do
  let mut g : Generator PCG64 := ⟨PCG64.new 42⟩
  let (x, g') := take Generator.random g 5; g := g'
  if x.map Float.toBits != [0x3fe8c43f79a2db24, 0x3fdc16959869e47e, 0x3feb79a2584ddb42,
      0x3fe650d6c1c2c011, 0x3fb81c01b5339380] then return false
  let (x, g') := take (·.integers 0 10) g 5; g := g'
  let mut ints := x
  for (lo, hi, e) in [((-5 : Int), (17 : Int), false), (0, 2 ^ 40, false), (0, 2 ^ 63 - 1, false),
      (-2 ^ 63, 2 ^ 63 - 1, false), (3, 3, true), (0, 2 ^ 32, false), (0, 2 ^ 32 - 1, false),
      (10, 20, true)] do
    let (x, g') := g.integers lo hi e; g := g'; ints := ints ++ [x]
  if ints != [5, 9, 7, 7, 7, 12, 140862428803, 4154077065378586294, -2383355780799197144, 3,
      784044719, 3980425317, 18] then return false
  let (x, g') := take (·.uniform (-3.0) 8.5) g 3; g := g'
  if x.map Float.toBits != [0x4019d8d73be882d4, 0x4000cb4a8cca2df0,
      0xbfd8c096c8747638] then return false
  let (x, g') := take Generator.standardNormal g 5; g := g'
  let (y, g') := g.normal 2.0 3.0; g := g'
  if (x ++ [y]).map Float.toBits != [0x3fd7999ce3808e60, 0xbfeeaf2a90687277, 0x3fec1c43ce68d5a9,
      0xbfa98fe395d163a3, 0xbfc7a991e6d81585, 0xbfa5e86448921600] then return false
  let (x, g') := take Generator.standardExponential g 5; g := g'
  let (y, g') := g.exponential 2.5; g := g'
  if (x ++ [y]).map Float.toBits != [0x3ffd685381f855cd, 0x3ff3a224c93e3a0d, 0x3fe4fc483743a32c,
      0x3fdab18c70cd28b4, 0x3fdd0330960acfc9, 0x3fc8aa28ee575dc8] then return false
  let (x, g') := g.shuffle (Array.range 20); g := g'
  if x != #[12, 8, 6, 14, 10, 18, 5, 7, 1, 13, 9, 19, 15, 16, 4, 3, 11, 2, 0, 17] then return false
  let (x, g') := g.permutation 30; g := g'
  if x != #[6, 25, 2, 8, 13, 4, 11, 27, 16, 18, 14, 29, 23, 3, 15, 26, 5, 0, 19, 24, 22, 28, 20, 1,
      10, 17, 7, 9, 21, 12] then return false
  let (a, g') := g.choice (Array.range 10) 5; g := g'
  let (b, g') := g.choice (Array.range 30) 7 false; g := g'
  let (c, g') := g.choice (Array.range 20000) 1000 false; g := g'
  let (d, g') := g.choiceWeighted (Array.range 5) #[0.1, 0.2, 0.3, 0.15, 0.25] 8; g := g'
  if a ++ b ++ c.extract 0 10 ++ d != #[4, 6, 6, 4, 8, 19, 29, 17, 1, 16, 15, 13, 19086, 13775,
      1104, 11665, 14498, 15099, 12738, 7732, 12339, 10572, 2, 2, 4, 2, 4, 4, 2,
      4] then return false
  let (x, g') := g.bytes 10; g := g'
  if x.toList != [62, 53, 19, 78, 43, 193, 77, 150, 91, 53] then return false
  return g.random.1.toBits == 0x3fd5cc3d56189706
#guard Id.run do
  let mut g : Generator PCG64 := ⟨PCG64.new (2 ^ 100 + 7)⟩
  let (x, g') := take Generator.random g 5; g := g'
  if x.map Float.toBits != [0x3fb0b902ba6d2968, 0x3fba9647f0c65340, 0x3f8d4225b79ff340,
      0x3fea10df8df5e87d, 0x3fc365d542952728] then return false
  let (x, g') := take (·.integers 0 10) g 5; g := g'
  let mut ints := x
  for (lo, hi, e) in [((-5 : Int), (17 : Int), false), (0, 2 ^ 40, false), (0, 2 ^ 63 - 1, false),
      (-2 ^ 63, 2 ^ 63 - 1, false), (3, 3, true), (0, 2 ^ 32, false), (0, 2 ^ 32 - 1, false),
      (10, 20, true)] do
    let (x, g') := g.integers lo hi e; g := g'; ints := ints ++ [x]
  if ints != [5, 6, 0, 4, 9, -2, 368818093437, 5781932628451485792, -5033677433306583244, 3,
      488737516, 832816316, 13] then return false
  let (x, g') := take (·.uniform (-3.0) 8.5) g 3; g := g'
  if x.map Float.toBits != [0xc004a723289c29b6, 0x4016feecd1714d26,
      0x3ffa83cef59878e0] then return false
  let (x, g') := take Generator.standardNormal g 5; g := g'
  let (y, g') := g.normal 2.0 3.0; g := g'
  if (x ++ [y]).map Float.toBits != [0xbfeaaa15568d0744, 0x3fe0b5d451a6427f, 0xbfc949aeaf64e8d4,
      0xbfea8ada807f06e9, 0xbfe8b79d88d23b8d, 0xc00737226c088f3a] then return false
  let (x, g') := take Generator.standardExponential g 5; g := g'
  let (y, g') := g.exponential 2.5; g := g'
  if (x ++ [y]).map Float.toBits != [0x3fb4b3ba6be6a3b0, 0x3fd4ceb0ba8e250d, 0x3fe55e2ad3e6ded9,
      0x3ffccda133247757, 0x3fd42af590678d41, 0x401a24afcae95179] then return false
  let (x, g') := g.shuffle (Array.range 20); g := g'
  if x != #[0, 16, 6, 19, 15, 8, 5, 10, 3, 18, 9, 14, 2, 12, 11, 13, 4, 17, 7, 1] then return false
  let (x, g') := g.permutation 30; g := g'
  if x != #[19, 10, 3, 16, 7, 26, 8, 17, 18, 4, 0, 24, 5, 6, 11, 14, 27, 15, 22, 25, 9, 2, 23, 1,
      21, 29, 12, 20, 13, 28] then return false
  let (a, g') := g.choice (Array.range 10) 5; g := g'
  let (b, g') := g.choice (Array.range 30) 7 false; g := g'
  let (c, g') := g.choice (Array.range 20000) 1000 false; g := g'
  let (d, g') := g.choiceWeighted (Array.range 5) #[0.1, 0.2, 0.3, 0.15, 0.25] 8; g := g'
  if a ++ b ++ c.extract 0 10 ++ d != #[2, 2, 3, 1, 4, 9, 18, 26, 15, 28, 11, 19, 7945, 5689,
      19790, 1114, 8377, 614, 10476, 7795, 13055, 2020, 1, 3, 4, 3, 0, 0, 2, 1] then return false
  let (x, g') := g.bytes 10; g := g'
  if x.toList != [177, 113, 225, 208, 189, 126, 208, 124, 195, 211] then return false
  return g.random.1.toBits == 0x3fea1fec050828f3
#guard Id.run do
  let mut g : Generator MT19937 := ⟨MT19937.new 42⟩
  let (x, g') := take Generator.random g 5; g := g'
  if x.map Float.toBits != [0x3fe1580393a2ff5c, 0x3fe3d450559d6841, 0x3fad5f92706ae7f0,
      0x3fe9fb1d5d653065, 0x3feb85e3e7458749] then return false
  let (x, g') := take (·.integers 0 10) g 5; g := g'
  let mut ints := x
  for (lo, hi, e) in [((-5 : Int), (17 : Int), false), (0, 2 ^ 40, false), (0, 2 ^ 63 - 1, false),
      (-2 ^ 63, 2 ^ 63 - 1, false), (3, 3, true), (0, 2 ^ 32, false), (0, 2 ^ 32 - 1, false),
      (10, 20, true)] do
    let (x, g') := g.integers lo hi e; g := g'; ints := ints ++ [x]
  if ints != [6, 0, 6, 2, 6, 14, 528605671986, 6776643508784171782, -6339387484255443234, 3,
      3129044111, 4024424934, 12] then return false
  let (x, g') := take (·.uniform (-3.0) 8.5) g 3; g := g'
  if x.map Float.toBits != [0xbffe9df853dc6bc7, 0x3ff075afbd2c8da4,
      0xbf88e19c5126f900] then return false
  let (x, g') := take Generator.standardNormal g 5; g := g'
  let (y, g') := g.normal 2.0 3.0; g := g'
  if (x ++ [y]).map Float.toBits != [0x3ff774916b0a4b00, 0xbffa4679f15f060b, 0xbfddeb3a940c69d7,
      0x3fe0b612fb0439b6, 0x3fed085782bd76c4, 0xbfed2e96c380483c] then return false
  let (x, g') := take Generator.standardExponential g 5; g := g'
  let (y, g') := g.exponential 2.5; g := g'
  if (x ++ [y]).map Float.toBits != [0x3fd09d3a60eeb8a0, 0x3fe9bfafdccc9dae, 0x3fe10c555ab612a6,
      0x3fda66012433ed8c, 0x3fa18d74289af1d2, 0x400496751410b712] then return false
  let (x, g') := g.shuffle (Array.range 20); g := g'
  if x != #[7, 3, 9, 16, 17, 18, 2, 1, 10, 11, 14, 4, 6, 12, 5, 0, 8, 13, 15, 19] then return false
  let (x, g') := g.permutation 30; g := g'
  if x != #[26, 14, 22, 28, 4, 5, 20, 18, 25, 7, 0, 21, 12, 13, 2, 16, 27, 9, 1, 15, 29, 24, 19,
      17, 3, 11, 6, 10, 23, 8] then return false
  let (a, g') := g.choice (Array.range 10) 5; g := g'
  let (b, g') := g.choice (Array.range 30) 7 false; g := g'
  let (c, g') := g.choice (Array.range 20000) 1000 false; g := g'
  let (d, g') := g.choiceWeighted (Array.range 5) #[0.1, 0.2, 0.3, 0.15, 0.25] 8; g := g'
  if a ++ b ++ c.extract 0 10 ++ d != #[9, 1, 2, 7, 4, 13, 17, 21, 10, 20, 25, 1, 13153, 10270,
      4201, 4796, 18170, 3833, 12626, 17281, 18239, 4450, 4, 0, 3, 4, 1, 1, 1, 4] then return false
  let (x, g') := g.bytes 10; g := g'
  if x.toList != [70, 174, 23, 29, 169, 125, 228, 47, 186, 50] then return false
  return g.random.1.toBits == 0x3fe2c444ee9adc4e
#guard Id.run do
  let mut g : Generator MT19937 := ⟨MT19937.new (2 ^ 100 + 7)⟩
  let (x, g') := take Generator.random g 5; g := g'
  if x.map Float.toBits != [0x3fe0a9b7c2dca87d, 0x3fbd7ef770b59380, 0x3fe959d19cfc8919,
      0x3fe336f56ff02162, 0x3fae1ef8dab6afe0] then return false
  let (x, g') := take (·.integers 0 10) g 5; g := g'
  let mut ints := x
  for (lo, hi, e) in [((-5 : Int), (17 : Int), false), (0, 2 ^ 40, false), (0, 2 ^ 63 - 1, false),
      (-2 ^ 63, 2 ^ 63 - 1, false), (3, 3, true), (0, 2 ^ 32, false), (0, 2 ^ 32 - 1, false),
      (10, 20, true)] do
    let (x, g') := g.integers lo hi e; g := g'; ints := ints ++ [x]
  if ints != [5, 2, 7, 3, 6, 14, 632166687590, 3819050251920995743, 5672774147055364351, 3,
      1624159453, 1622978808, 16] then return false
  let (x, g') := take (·.uniform (-3.0) 8.5) g 3; g := g'
  if x.map Float.toBits != [0xc003f522628f1dbd, 0x4017a95ba15e9094,
      0xc0005bcd8298a0e8] then return false
  let (x, g') := take Generator.standardNormal g 5; g := g'
  let (y, g') := g.normal 2.0 3.0; g := g'
  if (x ++ [y]).map Float.toBits != [0x3ff892bcde217c5a, 0xbfd22740f0730499, 0x3fcff2e7677f45d5,
      0xbff633dcb138b903, 0xbff2b40f8010a18f, 0x400a59282f2e529a] then return false
  let (x, g') := take Generator.standardExponential g 5; g := g'
  let (y, g') := g.exponential 2.5; g := g'
  if (x ++ [y]).map Float.toBits != [0x3fcd4415d9d11283, 0x4000c1ffa85016f4, 0x3fe03f71ec6ee316,
      0x400cdff915d04a18, 0x3fe92126582d7b7d, 0x40164a4593b3d461] then return false
  let (x, g') := g.shuffle (Array.range 20); g := g'
  if x != #[14, 6, 1, 19, 4, 0, 13, 5, 8, 17, 7, 2, 11, 18, 15, 16, 3, 9, 12, 10] then return false
  let (x, g') := g.permutation 30; g := g'
  if x != #[5, 22, 28, 9, 14, 11, 2, 21, 26, 3, 12, 20, 27, 25, 18, 19, 16, 15, 10, 7, 1, 4, 24,
      17, 0, 29, 8, 23, 13, 6] then return false
  let (a, g') := g.choice (Array.range 10) 5; g := g'
  let (b, g') := g.choice (Array.range 30) 7 false; g := g'
  let (c, g') := g.choice (Array.range 20000) 1000 false; g := g'
  let (d, g') := g.choiceWeighted (Array.range 5) #[0.1, 0.2, 0.3, 0.15, 0.25] 8; g := g'
  if a ++ b ++ c.extract 0 10 ++ d != #[6, 7, 9, 8, 3, 14, 0, 9, 26, 19, 20, 28, 2301, 7453, 10576,
      1886, 8711, 10585, 18354, 12838, 3267, 18216, 2, 1, 3, 3, 2, 2, 0, 2] then return false
  let (x, g') := g.bytes 10; g := g'
  if x.toList != [144, 40, 36, 118, 66, 149, 233, 178, 245, 119] then return false
  return g.random.1.toBits == 0x3fe7aed982c94805

/-! `RandomState` -/

#guard Id.run do
  let mut r : RandomState := .new 42
  let (x, r') := take RandomState.randomSample r 3; r := r'
  if x.map Float.toBits != [0x3fd7f8771e5f51ec, 0x3fee6c4068bbd654,
      0x3fe76c7e8f1e6751] then return false
  let (x, r') := take (·.randint 0 10) r 5; r := r'
  let mut ints := x
  for (lo, hi) in [((-5 : Int), (17 : Int)), (0, 2 ^ 40), (-2 ^ 63, 2 ^ 63 - 1), (0, 2 ^ 32)] do
    let (x, r') := r.randint lo hi; r := r'; ints := ints ++ [x]
  if ints != [4, 6, 9, 2, 6, 5, 871303592023, -3067534686115681181, 613608295] then return false
  let (x, r') := take RandomState.standardNormal r 5; r := r'
  let (y, r') := r.normal 2.0 3.0; r := r'
  if (x ++ [y]).map Float.toBits != [0xbfe2968dbd92f5c6, 0xbfe0ce30e955a81b, 0xbfe248bf0eafe838,
      0xbfed92162bdd65e8, 0xc004e68018c5ba96, 0x40136789214c0e26] then return false
  let (x, r') := take RandomState.standardExponential r 3; r := r'
  let (y, r') := r.exponential 2.5; r := r'
  let (z, r') := r.uniform (-3.0) 8.5; r := r'
  if (x ++ [y, z]).map Float.toBits != [0x3fd607bfdfe33a40, 0x3fee48ab92292ba0, 0x3fc33ae291ce9404,
      0x3feba4285e18e18d, 0x3ff3691bb75a8ec0] then return false
  let (x, r') := r.shuffle (Array.range 20); r := r'
  if x != #[19, 10, 7, 12, 9, 5, 17, 0, 3, 1, 13, 8, 15, 6, 16, 4, 2, 11, 18, 14] then return false
  let (a, r') := r.choice (Array.range 10) 5; r := r'
  let (b, r') := r.choice (Array.range 30) 7 false; r := r'
  let (d, r') := r.choiceWeighted (Array.range 5) #[0.1, 0.2, 0.3, 0.15, 0.25] 8; r := r'
  if a ++ b ++ d != #[4, 1, 3, 6, 7, 28, 0, 20, 12, 10, 15, 29, 1, 2, 1, 4, 0, 4, 4,
      1] then return false
  return (r.bytes 10).1.toList == [215, 229, 105, 1, 62, 188, 154, 3, 138, 20]
#guard Id.run do
  let mut r : RandomState := .ofArray #[1, 2, 3]
  let (x, r') := take RandomState.randomSample r 3; r := r'
  if x.map Float.toBits != [0x3fe383fbc97230c2, 0x3fec5fd27a5da181,
      0x3fde7c4d155e5af8] then return false
  let (x, r') := take (·.randint 0 10) r 5; r := r'
  let mut ints := x
  for (lo, hi) in [((-5 : Int), (17 : Int)), (0, 2 ^ 40), (-2 ^ 63, 2 ^ 63 - 1), (0, 2 ^ 32)] do
    let (x, r') := r.randint lo hi; r := r'; ints := ints ++ [x]
  if ints != [5, 9, 3, 3, 5, 3, 980729675268, 7559165452456142891, 2256005080] then return false
  let (x, r') := take RandomState.standardNormal r 5; r := r'
  let (y, r') := r.normal 2.0 3.0; r := r'
  if (x ++ [y]).map Float.toBits != [0xbfed8dbb0428cd42, 0x3fe3c1fbac35c735, 0x4009327fbc3d6a2f,
      0x3fcc24f734da2b15, 0xbfd27182383daf2e, 0xc012cbbe06f12964] then return false
  let (x, r') := take RandomState.standardExponential r 3; r := r'
  let (y, r') := r.exponential 2.5; r := r'
  let (z, r') := r.uniform (-3.0) 8.5; r := r'
  if (x ++ [y, z]).map Float.toBits != [0x3fe30a240ac1929d, 0x3ff237318db3ca90, 0x3fe58c12ce3ab75f,
      0x3ff4f34ea4138fcb, 0xc006c9ba37da7d2a] then return false
  let (x, r') := r.shuffle (Array.range 20); r := r'
  if x != #[6, 18, 17, 10, 13, 16, 14, 8, 7, 4, 11, 1, 9, 12, 0, 3, 2, 19, 5, 15] then return false
  let (a, r') := r.choice (Array.range 10) 5; r := r'
  let (b, r') := r.choice (Array.range 30) 7 false; r := r'
  let (d, r') := r.choiceWeighted (Array.range 5) #[0.1, 0.2, 0.3, 0.15, 0.25] 8; r := r'
  if a ++ b ++ d != #[5, 1, 7, 2, 4, 20, 11, 3, 4, 17, 27, 18, 0, 4, 0, 2, 4, 2, 0,
      1] then return false
  return (r.bytes 10).1.toList == [87, 2, 224, 178, 214, 162, 98, 59, 132, 202]
