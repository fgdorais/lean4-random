import Random.Compat.Julia.Random

open Random.Julia

/-! Sample outputs were generated with Julia 1.13, as in
```julia
using Random
r = Xoshiro(42); [rand(r, UInt64) for _ in 1:4]
```
Floating point outputs are compared through their bits. -/

/-- The first `n` outputs of `f`, from `s`, and the final state. -/
private def take (f : Xoshiro → α × Xoshiro) (s : Xoshiro) : Nat → List α × Xoshiro
  | 0 => ([], s)
  | n+1 => let (x, s) := f s; let (xs, s) := take f s n; (x :: xs, s)

/-! Seeds are hashed with SHA2-256. -/

#guard (take Xoshiro.next (.new 0) 4).1 == [7483834310384640143, 1264447279779482770,
  15903691748173685591, 1585882560285525296]
#guard (take Xoshiro.next (.new 42) 4).1 == [11609368420648930672, 8307287183603472652,
  8806607393865937907, 12970456375148098596]
#guard (take Xoshiro.next (.new (.int (-7))) 4).1 == [7808502995208603277, 2658766768733185745,
  1909513064301048827, 8038616325195535948]
#guard (take Xoshiro.next (.new (.int (2^62))) 4).1 == [8084044513141209786, 6749519982895634450,
  8131702079204130352, 125161979241281458]
#guard (take Xoshiro.next (.new (.int (2^100 + 7))) 4).1 == [17669199253732365441,
  17424702892918955531, 14454207882472189224, 9775517261746855355]
#guard (take Xoshiro.next (.new (.words32 #[1, 2, 3])) 4).1 == [13793989749793622998,
  17438267341093854097, 4370227167654819938, 4467457150287521714]
#guard (take Xoshiro.next (.new (.words64 #[5, 2^40])) 4).1 == [17138967198851211763,
  1613556982307515114, 9532985904400579481, 17464456344674122997]
#guard (take Xoshiro.next (.new (.string "hello")) 4).1 == [14952272278846981235,
  13236075943824432023, 13397699339016655779, 16503270422868407027]
#guard (take Xoshiro.next (.new (.string "abcd")) 4).1 == [12093896533099229319,
  13078307757264180483, 4932193074370318899, 5841384858116488515]
#guard (take Xoshiro.next (.new (.string "")) 4).1 == [14801777433255673202, 252724842997383573,
  7385343769820858891, 2506382389002081851]

#guard (take Xoshiro.next (Xoshiro.new 7).jump128 3).1 ==
  [201903799876915041, 12768796208583009136, 18250635294527397508]
#guard (take Xoshiro.next (Xoshiro.new 7).jump192 3).1 == [14563604746337901852,
  13517933123673933100, 15089772172939587724]

/-! Scalars, as `rand(r, UInt128)`, `rand(r, Bool)`, `rand(r)`, `rand(r, Float32)`, `rand(r, 1:6)`
and `rand(r, Int128(0):Int128(10)^30)`. -/

#guard
  let r := Xoshiro.new 42
  let (_, r) := take (·.randBits 32) r 1
  let (_, r) := take (·.randBits 16) r 1
  let (_, r) := take (·.randBits 8) r 1
  let (_, r) := take (·.randBits 64) r 1
  let (_, r) := take (·.randBits 32) r 1
  let (_, r) := take (·.randBits 8) r 1
  let (u, r) := r.randU128
  let (_, r) := r.randU128
  let (b, r) := take Xoshiro.randBool r 3
  let (x, r) := r.randF64
  let (y, r) := r.randF32
  let (z, r) := take (·.randRange 1 6) r 5
  u == 208755822457743308233531040373831738485 && b == [true, true, true] &&
    x.toBits == 4598497144744133712 && y.toBits == 1057230886 &&
    z == [1, 2, 2, 3, 3] && (r.randRange (-5) 5 32).1 == -5

#guard
  let r := Xoshiro.new 1
  let (_, r) := take (·.randBits 64) r 15
  let (_, r) := take (·.randRange 1 6) r 5
  let (_, r) := r.randRange (-5) 5 32
  let (_, r) := r.randRange 0 255 8
  let (a, r) := r.randRange (-2^63) (2^63 - 1)
  let (_, r) := r.randRange (-2^31) (2^31 - 1) 32
  let (b, r) := r.randRange (-1000000007) 1000000007
  let (c, r) := r.randRange 0 (2^62)
  let (d, _) := r.randRange 0 (10^30) 128
  [a, b, c, d] ==
    [-4226713724058747719, -12819089, 4152088084341381207, 819232156857245414453411208272]

/-! Arrays of 64 bytes or more are filled with 8 interleaved streams. -/

#guard
  let (a, r) := (Xoshiro.new 42).randBytes 70
  let (b, _) := r.randBytes 7
  a.toList == [95, 254, 88, 116, 38, 98, 111, 44, 225, 128, 67, 169, 118, 106, 88, 82, 221, 58, 106,
    171, 72, 168, 50, 66, 253, 216, 117, 35, 21, 185, 155, 42, 172, 75, 176, 8, 156, 116, 234, 134,
    22, 79, 6, 134, 185, 86, 167, 123, 211, 48, 250, 222, 15, 132, 2, 100, 108, 48, 117, 51, 184,
    216, 129, 205, 63, 94, 192, 70, 75, 220] &&
    b.toList == [151, 57, 4, 192, 211, 27, 82]

#guard
  let (a, r) := (Xoshiro.new 42).randArrayF64 3
  let (b, _) := r.randArrayF64 20
  a.toList.map Float.toBits == [4603843856469421401, 4601784205058143686, 4602271822450978124] &&
    [b[0]!, b[8]!, b[19]!].map Float.toBits ==
      [4595164604414409452, 4601488323586987442, 4604599391011808936]

/-! `randn` and `randexp` use Julia's ziggurat tables. Arrays of 7 or more normal or exponential
deviates are drawn in bulk first, so they differ from repeated scalar calls. -/

#guard (take Xoshiro.randn (.new 42) 4).1.map Float.toBits == [4605276095532517479,
  13829472318089810145, 13829417688401808304, 13828151829969245322]
#guard (take Xoshiro.randexp (.new 42) 4).1.map Float.toBits == [4609216137457607642,
  4604214868029014507, 4603135151857323238, 4607468238875989625]

#guard
  let (a, r) := (Xoshiro.new 42).randnArray 5
  let (b, _) := r.randnArray 100
  a.toList.map Float.toBits == [4605276095532517479, 13829472318089810145, 13829417688401808304,
    13828151829969245322, 13827872068470985106] &&
    [b[0]!, b[49]!, b[99]!].map Float.toBits ==
      [4602259775076962158, 4599622410366818126, 4608073949895219551]

#guard
  let (a, _) := (Xoshiro.new 42).randexpArray 12
  [a[0]!, a[5]!, a[11]!].map Float.toBits ==
    [4599506367365211028, 4604005781359515743, 4596853886137067405]

/-! `shuffle!`, `randperm` and `randcycle`. -/

#guard
  let (a, r) := (Xoshiro.new 42).shuffle ((Array.range 10).map (· + 1))
  let (b, r) := r.randperm 10
  let (c, _) := r.randcycle 10
  a.toList == [1, 7, 2, 5, 10, 3, 9, 6, 4, 8] && b.toList == [8, 10, 9, 7, 3, 5, 1, 2, 4, 6] &&
    c.toList == [6, 1, 9, 10, 2, 4, 3, 5, 8, 7]
