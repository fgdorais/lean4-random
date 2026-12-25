import Random

open Random

/-! States read from and written in the forms of other languages. The words of the imported Mersenne
Twister blocks are `f i = (2654435761 i + 12345) mod 2³²`, and exported states are compared through
the checksum `∑ (i + 1) xᵢ`. The sample values come from CPython 3.13, NumPy 2.5.3, R 4.3.3,
OpenJDK 21, glibc 2.39 and g++ 13.3 (libstdc++). -/

/-- The block of words `f i`. -/
private def block : Vector UInt32 624 := .ofFn fun i => (2654435761 * i.val + 12345).toUInt32

/-- The checksum `∑ (i + 1) xᵢ` modulo `m`. -/
private def checksum (xs : Array Nat) (m : Nat := 2 ^ 64) : Nat :=
  (xs.zipIdx.foldl (fun s (x, i) => s + (i + 1) * x) 0) % m

/-- The outputs of `f`, `n` at a time, after skipping the numbers of `skip`. -/
private def outputs (f : σ → α × σ) (s : σ) : List Nat → List α
  | [] => []
  | k :: ks =>
    let s := (List.range k).foldl (fun s _ => (f s).2) s
    let (x, s) := f s
    x :: outputs f s ks

/-! ### The block form of the Mersenne Twister -/

section
open MersenneTwister

/-- `ofBlock` inverts `toBlock`, and gives the same outputs. -/
private def roundTrip (s : MT19937) : Bool :=
  let (b, p) := s.toBlock
  let t := MT19937.ofBlock b p
  t.toBlock == (b, p) && (s.fill 1500).1 == (t.fill 1500).1

#guard [0, 1, 5, 226, 227, 228, 396, 397, 398, 622, 623, 624, 700, 1300].all fun k =>
  roundTrip ((MT19937.init 5489).update k)

#guard [0, 1, 155, 156, 157, 311, 312, 400].all fun k =>
  let s := (MT19937_64.init 5489).update k
  let (b, p) := s.toBlock
  let t := MT19937_64.ofBlock b p
  t.toBlock == (b, p) && (s.fill 700).1 == (t.fill 700).1

-- The generic `ofBlock` agrees with the fast one.
#guard [1, 100, 623, 624].all fun k =>
  let (b, p) := ((MT19937.ofBlock block 624).update k).toBlock
  (State.ofBlock (cfg := mt19937) (b.map UInt32.toBitVec) p).toBlock.2 == p &&
    (MT19937.ofState (State.ofBlock (b.map UInt32.toBitVec) p)).toBlock == (b, p)

end

/-! ### Python: `random.getstate()` and `random.setstate()` -/

section
open Random.Python

#guard [(0, 436850260849564, 624), (1, 404589030354055, 1), (5, 404589030354055, 5),
    (624, 404589030354055, 624), (700, 416347753711415, 76)].all fun (k, c, p) =>
  let s := (List.range k).foldl (fun s _ => (s.getrandbits 32).2) (Python.Random.seed 42)
  let (key, pos, g) := s.getstate
  checksum (key.toArray.map UInt32.toNat) == c && pos == p && g.isNone

#guard
  let (key, pos, g) := ((Python.Random.seed 42).gauss).2.getstate
  checksum (key.toArray.map UInt32.toNat) == 404589030354055 && pos == 4 &&
    g.map Float.toBits == some 13818769565865503612

-- The state of `setstate` with the block of words `f i` at `624`, after `k` outputs, and the
-- outputs from it.
#guard [(0, 417166518913576, 624, [3543934602, 1466032933, 2814189283, 761010459]),
    (1, 449995024086289, 1, [1466032933, 2814189283, 2425991411, 2069044470]),
    (100, 449995024086289, 100, [4176043834, 3372750760, 4077461160, 4103867743]),
    (623, 449995024086289, 623, [3239157989, 4111298291, 1829733655, 1574768998])].all
  fun (k, c, p, xs) =>
    let s := (List.range k).foldl (fun s _ => (s.getrandbits 32).2)
      (Python.Random.setstate block 624)
    let (key, pos, _) := s.getstate
    checksum (key.toArray.map UInt32.toNat) == c && pos == p &&
      outputs (·.getrandbits 32) (Python.Random.setstate key pos) [0, 0, 0, 700] == xs

#guard
  let s := (List.range 704).foldl (fun s _ => (s.getrandbits 32).2)
    (Python.Random.setstate block 624 (some 0.5))
  let (g₁, s) := s.gauss
  let (g₂, _) := s.gauss
  g₁ == 0.5 && g₂.toBits == 13831079118031427606

end

/-! ### NumPy: the `state` property of bit generators and `RandomState.get_state()` -/

section
open Random.NumPy

#guard [(0, 427975730948656, 623), (1, 427975730948656, 624), (700, 429787889765995, 75)].all
  fun (k, c, p) =>
    let s := (List.range k).foldl (fun s _ => (BitGenerator.next32 s).2) (MT19937.new 42)
    let (key, pos) := s.getState
    checksum (key.toArray.map UInt32.toNat) == c && pos == p

#guard [(0, [55453292, 2865120046, 1680515573, 3969541971]),
    (5, [876181778, 3533554009, 2632356793, 31460750]),
    (623, [2213025064, 3543934602, 1466032933, 4218480088]),
    (624, [3543934602, 1466032933, 2814189283, 761010459])].all fun (p, xs) =>
  outputs BitGenerator.next32 (MT19937.setState block p) [0, 0, 0, 700] == xs

#guard
  let s := (List.range 3).foldl (fun s _ => (BitGenerator.next32 s).2) (PCG64.new 42)
  s.getState == (180456145198944327624639367796045148994,
    332724090758049132448979897138935081983, some 1884968545)

#guard
  let s := PCG64.setState (123456789 * 2 ^ 70 + 987654321) (2 ^ 100 + 7) (some 777)
  let (xs, s) := (outputs BitGenerator.next32 s [0, 0, 0], (List.range 3).foldl
    (fun s _ => (BitGenerator.next32 s).2) s)
  xs == [777, 1282087909, 1926395728] &&
    outputs BitGenerator.next64 s [0, 0] == [9705073582768661364, 10286877390127957245]

#guard
  let s := (List.range 3).foldl (fun s _ => (BitGenerator.next32 s).2) (PCG64DXSM.new 42)
  s.getState == (122058495202826665760843561085463962578,
    332724090758049132448979897138935081983, some 29227293)

#guard
  let s := PCG64DXSM.setState (123456789 * 2 ^ 70 + 987654321) (2 ^ 100 + 7) (some 777)
  let (xs, s) := (outputs BitGenerator.next32 s [0, 0, 0], (List.range 3).foldl
    (fun s _ => (BitGenerator.next32 s).2) s)
  xs == [777, 731102894, 1717783748] &&
    outputs BitGenerator.next64 s [0, 0] == [14055598413876613662, 9323769468620850669]

#guard (BitGenerator.next32 (SFC64.new 42)).2.getState ==
  (#v[632187172993441597, 6345275921780437255, 7381917709939076592, 14], some 2276057983)

#guard
  let s := SFC64.setState #v[1, 2, 3, 4]
  let (xs, s) := (outputs BitGenerator.next64 s [0, 0, 0], (List.range 3).foldl
    (fun s _ => (BitGenerator.next64 s).2) s)
  xs == [7, 34, 452984928] && outputs BitGenerator.next32 s [0, 0] == [1510171000, 1769472]

#guard
  let s := (List.range 2).foldl (fun s _ => (BitGenerator.next64 s).2) (Philox.new 42)
  (BitGenerator.next32 s).2.getState ==
    (#v[1, 0, 0, 0], #v[11465652750463011511, 15382171918060459190],
      #v[1587852024645073290, 2611271723512893552, 4982337093617253890, 16123152800351476682], 3,
      some 1160040752)

#guard
  let s (p : Nat) :=
    Philox.setState #v[2 ^ 64 - 1, 2 ^ 64 - 1, 5, 0] #v[11, 22] #v[100, 200, 300, 400] p
  let blk := [5005058657839862851, 6452583379961132199, 12568642105105533908, 8620689216374647349,
    10339531760515294192, 9152044814421004105]
  outputs BitGenerator.next64 (s 1) [0, 0, 0, 0, 0, 0] == [200, 300, 400] ++ blk.take 3 &&
    outputs BitGenerator.next64 (s 2) [0, 0, 0, 0, 0, 0] == [300, 400] ++ blk.take 4 &&
    outputs BitGenerator.next64 (s 4) [0, 0, 0, 0, 0, 0] == blk

#guard
  let (key, pos, g) := (RandomState.new 42).standardNormal.2.getState
  checksum (key.toArray.map UInt32.toNat) == 426890883796300 && pos == 4 &&
    g.map Float.toBits == some 13817521553587176746

#guard
  let r := RandomState.setState block 100 (some 0.25)
  let (a, r) := r.randomSample
  let (b, r) := r.randomSample
  let (c, r) := r.standardNormal
  let (d, _) := r.standardNormal
  [a, b, c, d].map Float.toBits ==
    [4599913012816147324, 4605317033580102878, 4598175219545276416, 4612302064240125289]

end

/-! ### R: `.Random.seed` -/

section
open Random.R

#guard
  let s := (List.range 3).foldl (fun s _ => (s.runif).2) (RNG.setSeed 42)
  let v := s.randomSeed
  v[0] == 10403 && v[1] == 3 &&
    checksum ((List.range 624).toArray.map fun i => v[i + 2]!.toUInt32.toNat) (2 ^ 53) ==
      425685641300640

#guard [(0, [4605607389083729920, 4599820607712919552, 4604077002228498432]),
    (100, [4599913012730527744, 4605609902279229440, 4605317033612017664]),
    (624, [4605607389083729920, 4599820607712919552, 4604077002228498432])].all fun (p, xs) =>
  let seed : Vector Int32 626 := .ofFn fun i =>
    if h : 2 ≤ i.val then block[i.val - 2].toInt32 else if i.val = 0 then 10403 else p
  (outputs RNG.runif (RNG.ofRandomSeed seed) [0, 0, 0]).map Float.toBits == xs

end

/-! ### Java: the fields `seed`, `nextNextGaussian` and `haveNextNextGaussian` -/

section
open Random.Java

#guard
  let (seed, g) := ((Java.Random.new 42).nextInt.2.nextGaussian).2.toState
  seed == 187335379451726 && g.map Float.toBits == some 4593854801907713557

#guard
  let s := Java.Random.ofState 123456789012345 (some 0.75)
  let (a, s) := s.nextInt
  let (b, s) := s.nextInt
  let (c, s) := s.nextGaussian
  let (d, _) := s.nextGaussian
  a.toUInt32 == 4047731770 && b == 1001454585 && c.toBits == 4604930618986332160 &&
    d.toBits == 13834750454386633327

end

/-! ### glibc: `seed48` -/

section
open Random.Glibc

#guard outputs Drand48.lrand48 (Drand48.seed48 #v[1, 2, 3]) [0, 0] == [949179875, 565063343]
#guard (Drand48.lrand48 (Drand48.srand48 42)).2.getSeed48 == #v[20737, 12478, 48793]

end

/-! ### C++: text states of libstdc++ -/

section
open MersenneTwister LinearCongruential SubtractWithCarry DiscardBlock ShuffleOrder

/-- The number of numbers in the text state of `s`, and their checksum. -/
private def textSum [Cpp.TextState σ] (s : σ) : Nat × Nat :=
  let ns := (Cpp.toText s).splitToList (· == ' ') |>.map String.toNat! |>.toArray
  (ns.size, checksum ns)

#guard textSum ((MT19937.init 42).update 5) == (625, 426890883799425)
#guard textSum (MT19937.init 42) == (625, 422226975302078)
#guard textSum (mt19937.init 42) == (625, 422226975302078)
#guard textSum ((MT19937_64.init 42).update 700) == (313, 3855723976895006860)
#guard textSum ((MinStd.init 42 : MinStdRand).update 5) == (1, 1404753842)
#guard textSum ((Ranlux24Base.init 42).update 5) == (26, 2590255547)
#guard textSum ((ranlux24_base.init 42).update 5) == (26, 2590255547)
#guard textSum ((Ranlux48Base.init 42).update 5) == (14, 13028666302777976)
#guard textSum ((Ranlux24.init 42).update 30) == (27, 2299069840)
#guard textSum ((Ranlux48.init 42).update 30) == (15, 13884242140403720)
#guard textSum ((KnuthB.init 42).update 5) == (258, 35420674104601)

/-- The text of the block of words `f i` at the position `p`. -/
private def mtText (p : Nat) : String := " ".intercalate (block.toList.map toString) ++ s!" {p}"

/-- Three outputs, then the one after skipping 1000. -/
private def outs [Engine σ α] (s : σ) : List Nat :=
  outputs (fun s => let (x, s) := Engine.next s; (Engine.toNat σ x, s)) s [0, 0, 0, 1000]

#guard outs (Cpp.ofText! (σ := MT19937) (mtText 624)) ==
  [3543934602, 1466032933, 2814189283, 437154239]

-- The text state after reading the block of words `f i` at `624` and `k` outputs, and the outputs
-- from it.
#guard [(1, 449995024086914, [1466032933, 2814189283, 2425991411, 1852629215]),
    (100, 449995024148789, [4176043834, 3372750760, 4077461160, 786331715]),
    (623, 449995024475664, [3239157989, 4111298291, 1829733655, 1559787559])].all fun (k, c, xs) =>
  let t := Cpp.toText ((Cpp.ofText! (σ := MT19937) (mtText 624)).update k)
  textSum (Cpp.ofText! (σ := MT19937) t) == (625, c) && outs (Cpp.ofText! (σ := MT19937) t) == xs &&
    (Cpp.ofText? (σ := State mt19937) t).map outs == some xs

#guard
  let t := " ".intercalate ((List.range 312).map fun i => toString
    ((0x9E3779B97F4A7C15 * i + 12345) % 2 ^ 64)) ++ " 200"
  outs (Cpp.ofText! (σ := MT19937_64) t) ==
    [15755265700221563214, 11096269812938749448, 8723832803524704946, 10478109493468926653]

#guard outs (Cpp.ofText! (σ := MinStdRand0) "123456789") ==
  [469049721, 2053676357, 1781357515, 280090584]

/-- The text of a `ranlux24_base` state. -/
private def ranluxText : String :=
  " ".intercalate ((List.range 24).map fun i => toString ((2654435761 * i + 12345) % 2 ^ 24)) ++
    " 1 5"

#guard outs (Cpp.ofText! (σ := Ranlux24Base) ranluxText) == [567213, 567214, 567214, 45034]
#guard outs (Cpp.ofText! (σ := Ranlux24) (ranluxText ++ " 20")) ==
  [567213, 567214, 567214, 11651981]

#guard
  let t := "99 " ++ " ".intercalate ((List.range 256).map fun i =>
    toString ((2654435761 * i + 12345) % 2147483646 + 1)) ++ " 777"
  outs (Cpp.ofText! (σ := KnuthB) t) == [12346, 1663893, 47762240, 564443905]

-- Text states read back to the same states.
#guard
  let s := (KnuthB.init 42).update 5
  (Cpp.ofText? (σ := KnuthB) (Cpp.toText s)).map Cpp.toText == some (Cpp.toText s)

#guard (Cpp.ofText? (σ := MinStdRand) "2147483647").isNone
#guard (Cpp.ofText? (σ := MinStdRand) "1 2").isNone

end
