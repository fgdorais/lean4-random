import Random.Compat.Java

open Random.Java

/-! Sample outputs were generated with OpenJDK 21, as in
```java
Random r = new Random(42);
System.out.println(r.nextInt() + " " + r.nextInt(1000));
```
Floating point outputs are compared through their bits. -/

#guard
  let r := Random.new 42
  let (a, r) := r.nextInt
  let (b, r) := r.nextIntBelow 1000
  let (c, r) := r.nextIntRange (-5) 17
  let (d, r) := r.nextLong
  let (e, r) := r.nextLongBelow 1000000000000
  let (f, _) := r.nextBoolean
  a == -1170105035 && b == 763 && c == 3 && d == 884324181205335268 && e == 759563087553 && f

#guard
  let r := Random.new 42
  let (a, r) := r.nextDouble
  let (b, r) := r.nextFloat
  let (c, r) := r.nextGaussian
  let (d, _) := r.nextGaussian
  a.toBits == 4604728530581845079 && b.toBits == 1060038587 &&
    c.toBits == 4598480988842935332 && d.toBits == 13826278528709969571

#guard ((Random.new (-7)).shuffle (Array.range 10)).1 == #[1, 4, 7, 8, 9, 0, 3, 5, 6, 2]
#guard ((Random.new 42).nextBytes 6).1.toList == [53, 157, 65, 186, 247, 138]

#guard (Random.strictLog 0.3).toBits == 13831473067500349217
#guard (Random.strictLog 1e300).toBits == 4649287341619838901
