import Random.Engine.Philox.Philox4

open Random.Philox

/-! Known-answer tests from the `kat_vectors` file of the Random123 library: counter, key and
output, for 7 and 10 rounds. -/

#guard philox2x32.philox #v[0] #v[0, 0] == #v[0xff1dae59, 0x6cd10df2]
#guard philox2x32.philox #v[0xffffffff] #v[0xffffffff, 0xffffffff] == #v[0x2c3f628b, 0xab4fd7ad]
#guard philox2x32.philox #v[0x13198a2e] #v[0x243f6a88, 0x85a308d3] == #v[0xdd7ce038, 0xf62a4c12]
#guard { philox2x32 with roundCount := 7 }.philox #v[0x13198a2e] #v[0x243f6a88, 0x85a308d3] ==
  #v[0xbedbbe6b, 0xe4c770b3]

#guard philox4x32.philox #v[0, 0] #v[0, 0, 0, 0] ==
  #v[0x6627e8d5, 0xe169c58d, 0xbc57ac4c, 0x9b00dbd8]
#guard philox4x32.philox #v[0xffffffff, 0xffffffff]
    #v[0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff] ==
  #v[0x408f276d, 0x41c83b0e, 0xa20bc7c6, 0x6d5451fd]
#guard philox4x32.philox #v[0xa4093822, 0x299f31d0]
    #v[0x243f6a88, 0x85a308d3, 0x13198a2e, 0x03707344] ==
  #v[0xd16cfe09, 0x94fdcceb, 0x5001e420, 0x24126ea1]
#guard { philox4x32 with roundCount := 7 }.philox #v[0xa4093822, 0x299f31d0]
    #v[0x243f6a88, 0x85a308d3, 0x13198a2e, 0x03707344] ==
  #v[0x4dfccaba, 0x190a87f0, 0xc47362ba, 0xb6b5242a]

#guard philox2x64.philox #v[0] #v[0, 0] == #v[0xca00a0459843d731, 0x66c24222c9a845b5]
#guard philox2x64.philox #v[0xffffffffffffffff] #v[0xffffffffffffffff, 0xffffffffffffffff] ==
  #v[0x65b021d60cd8310f, 0x4d02f3222f86df20]
#guard philox2x64.philox #v[0xa4093822299f31d0] #v[0x243f6a8885a308d3, 0x13198a2e03707344] ==
  #v[0x0a5e742c2997341c, 0xb0f883d38000de5d]
#guard { philox2x64 with roundCount := 7 }.philox #v[0xa4093822299f31d0]
    #v[0x243f6a8885a308d3, 0x13198a2e03707344] ==
  #v[0x98ed1534392bf372, 0x67528b1568882fd5]

#guard philox4x64.philox #v[0, 0] #v[0, 0, 0, 0] ==
  #v[0x16554d9eca36314c, 0xdb20fe9d672d0fdc, 0xd7e772cee186176b, 0x7e68b68aec7ba23b]
#guard philox4x64.philox #v[0xffffffffffffffff, 0xffffffffffffffff]
    #v[0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff] ==
  #v[0x87b092c3013fe90b, 0x438c3c67be8d0224, 0x9cc7d7c69cd777b6, 0xa09caebf594f0ba0]
#guard philox4x64.philox #v[0x452821e638d01377, 0xbe5466cf34e90c6c]
    #v[0x243f6a8885a308d3, 0x13198a2e03707344, 0xa4093822299f31d0, 0x082efa98ec4e6c89] ==
  #v[0xa528f45403e61d95, 0x38c72dbd566e9788, 0xa5a1610e72fd18b5, 0x57bd43b5e52b7fe6]
#guard { philox4x64 with roundCount := 7 }.philox #v[0x452821e638d01377, 0xbe5466cf34e90c6c]
    #v[0x243f6a8885a308d3, 0x13198a2e03707344, 0xa4093822299f31d0, 0x082efa98ec4e6c89] ==
  #v[0x513a366704edf755, 0xf05d9924c07044d3, 0xbef2cb9cbea74c6c, 0x8db948de4caa1f8a]

/-! The C++ standard specifies the 10000th output of `std::philox4x32` and `std::philox4x64` when
default constructed. -/

#guard (philox4x32.init.update 9999).next.1 == 1955073260
#guard (philox4x64.init.update 9999).next.1 == 3409172418970261260
#guard (Philox4x32.init.update 9999).next.1 == 1955073260
#guard (Philox4x64.init.update 9999).next.1 == 3409172418970261260

/-! The fast bijections agree with the Random123 vectors. -/

#guard Philox4x32.philox #v[0xa4093822, 0x299f31d0]
    #v[0x243f6a88, 0x85a308d3, 0x13198a2e, 0x03707344] ==
  #v[0xd16cfe09, 0x94fdcceb, 0x5001e420, 0x24126ea1]
#guard Philox4x64.philox #v[0x452821e638d01377, 0xbe5466cf34e90c6c]
    #v[0x243f6a8885a308d3, 0x13198a2e03707344, 0xa4093822299f31d0, 0x082efa98ec4e6c89] ==
  #v[0xa528f45403e61d95, 0x38c72dbd566e9788, 0xa5a1610e72fd18b5, 0x57bd43b5e52b7fe6]

/-! Counter increments carry across words. -/

#guard philox4x32.incr #v[0xffffffff, 0xffffffff, 5, 0] == #v[0, 0, 6, 0]
#guard philox4x32.incr #v[-1, -1, -1, -1] == #v[0, 0, 0, 0]
#guard
  (Philox4x32.ofKey #v[1, 2] #v[0xffffffff, 0xffffffff, 0xffffffff, 7]).next.2.toState.counter ==
  #v[0, 0, 0, 8]

/-! Agreement with the generic implementation. -/

/-- The first `n` outputs of a generator, with the final state. -/
private def take [Std.Stream σ α] (s : σ) : Nat → List α × σ
  | 0 => ([], s)
  | n+1 => match Std.Stream.next? s with
    | some (x, s) => let (xs, s) := take s n; (x :: xs, s)
    | none => ([], s)

#guard
  let (xs, s) := take (Philox4x32.ofKey #v[42, 7] #v[0xfffffffe, 0xffffffff, 3, 4]) 100
  let (ys, t) := take (philox4x32.ofKey #v[42, 7] #v[0xfffffffe, 0xffffffff, 3, 4]) 100
  xs.map UInt32.toBitVec == ys && s.toState.counter == t.counter && s.toState.output == t.output &&
    s.index == t.index

#guard
  let (xs, s) := take (Philox4x64.init 42) 100
  let (ys, t) := take (philox4x64.init 42) 100
  xs.map UInt64.toBitVec == ys && s.toState.counter == t.counter && s.toState.output == t.output &&
    s.index == t.index

#guard
  let s := philox4x64.init.update 7
  (Philox4x64.ofState s).toState.output == s.output &&
    (Philox4x64.ofState s).next.1.toBitVec == s.next.1

/-! NumPy's `Philox(key=[0x1234, 0x5678], counter=5)` increments its counter before each block, so
its outputs `random_raw(5)` are those of `Philox4x64` from the counter `6`. -/

#guard
  let (xs, _) := take (Philox4x64.ofKey #v[0x1234, 0x5678] #v[6, 0, 0, 0]) 5
  xs == [710346336471184049, 7781835020499526211, 3027373716814766943, 1743934459308667077,
    13495255824282023624]
