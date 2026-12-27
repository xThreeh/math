/-! # The program for the matrices of order `m + 1`

It adds the last vertex to each relation `A` on the first `m ≤ 6` vertices, as in `card_good`. A relation is a number
`code < 2 ^ (m * m)` whose bit `m * i + k` says whether `A i k`, a set of vertices is a number below `2 ^ m`, and a
family of sets is a word of 64 bits. It uses only the core of Lean. `SquareWithoutZeros.Count` proves what it computes.
-/

namespace SquareWithoutZeros

/-- The set of the `t < k` with `p t`, as bits. -/
@[specialize] def bits (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => bits p k + if p k then 2 ^ k else 0

/-- Whether `p t` holds for some `t < k`. -/
@[specialize] def anyBelow (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => anyBelow p k || p k

/-- The words `f t` for `t < k`, joined by `and`. -/
@[specialize] def allBelow (f : Nat → UInt64) : Nat → UInt64
  | 0 => 0xFFFFFFFFFFFFFFFF
  | k + 1 => allBelow f k &&& f k

/-- `acc + f a + f (a + 1) + ... + f (a + k - 1)`. -/
@[specialize] def sumFrom (f : Nat → Nat) (a : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => sumFrom f (a + 1) k (acc + f a)

/-- The family of the sets `t < 2 ^ m` with `p t`. -/
def fam (m : Nat) (p : Nat → Bool) : UInt64 := UInt64.ofNat (bits p (2 ^ m))

/-- The families `fam m (p s)` for the sets `s < 2 ^ m`. -/
def famTable (m : Nat) (p : Nat → Nat → Bool) : Array UInt64 := Array.ofFn fun s : Fin (2 ^ m) => fam m (p s.1)

/-- The number of bits of `x` below `k`. -/
def ones (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => ones x k + if x.testBit k then 1 else 0

/-- The number of bits of each number of 16 bits. -/
def onesTable : Array Nat := Array.ofFn fun x : Fin 65536 => ones x.1 16

/-- The number of bits of a word. -/
def pop (T : Array Nat) (x : UInt64) : Nat :=
  T.getD (x &&& 0xFFFF).toNat 0 + T.getD ((x >>> 16) &&& 0xFFFF).toNat 0 +
    T.getD ((x >>> 32) &&& 0xFFFF).toNat 0 + T.getD (x >>> 48).toNat 0

/-- The tables that the program uses. -/
structure Tables where
  /-- The families of the sets that meet `s`. -/
  meets : Array UInt64
  /-- The families of the sets that contain `s`. -/
  contains : Array UInt64
  /-- The families of the sets disjoint from `s`. -/
  disjoint : Array UInt64
  /-- `onesTable`. -/
  ones : Array Nat

/-- The tables for `m` vertices. -/
def tables (m : Nat) : Tables where
  meets := famTable m fun s t => s &&& t != 0
  contains := famTable m fun s t => s &&& t == s
  disjoint := famTable m fun s t => s &&& t == 0
  ones := onesTable

/-- Row `i` of the relation: the out-neighbours of `i`. -/
def row (m code i : Nat) : Nat := code / 2 ^ (m * i) % 2 ^ m

/-- The vertices `j` reached from `i` by a walk of length two. -/
def reach (m code i : Nat) : Nat :=
  bits (fun j => anyBelow (fun k => (row m code i).testBit k && (row m code k).testBit j) m) m

/-- Column `j`: the in-neighbours of `j`. -/
def column (m code j : Nat) : Nat := bits (fun k => (row m code k).testBit j) m

/-- The vertices `i` from which some vertex is not reached. -/
def zeroRows (m code : Nat) : Nat := bits (fun i => anyBelow (fun j => !(reach m code i).testBit j) m) m

/-- The vertices `j` that some vertex does not reach. -/
def zeroColumns (m code : Nat) : Nat := bits (fun j => anyBelow (fun i => !(reach m code i).testBit j) m) m

/-- The family `C A l` of `card_good`. -/
def famC (T : Tables) (m code : Nat) (l : Bool) : UInt64 :=
  T.contains.getD (zeroRows m code) 0 &&&
    allBelow (fun i => T.meets.getD (row m code i) 0 ||| if l then T.contains.getD (2 ^ i) 0 else 0) m

/-- The family `R A l` of `card_good`. -/
def famR (T : Tables) (m code : Nat) (l : Bool) : UInt64 :=
  T.contains.getD (zeroColumns m code) 0 &&&
    allBelow (fun j => T.meets.getD (column m code j) 0 ||| if l then T.contains.getD (2 ^ j) 0 else 0) m

/-- The number of extensions of the relation `code`, as in `card_extensions`. -/
def extensions (T : Tables) (m code : Nat) : Nat :=
  let c1 := famC T m code true
  let r1 := famR T m code true
  let c0 := famC T m code false
  let r0 := famR T m code false
  let d := sumFrom (fun t => if (c0 >>> t.toUInt64) &&& 1 != 0 then pop T.ones (r0 &&& T.disjoint.getD t 0) else 0)
    0 (2 ^ m) 0
  pop T.ones c1 * pop T.ones r1 + (pop T.ones c0 * pop T.ones r0 - d)

/-- The sum of `f` over `[a, a + k)`, split into 64 tasks that run in parallel. -/
def parallelSum (f : Nat → Nat) (k : Nat) : Nat :=
  let parts := (List.range 64).map fun h =>
    Task.spawn fun _ => sumFrom f (h * k / 64) ((h + 1) * k / 64 - h * k / 64) 0
  parts.foldl (fun acc t => acc + t.get) 0

/-- The number of binary matrices of order `m + 1` whose square has no zero entry, for `m ≤ 6`. -/
def total (m : Nat) : Nat :=
  let T := tables m
  parallelSum (extensions T m) (2 ^ (m * m))

/-- `m` and the number for the order `m + 1`, from Table 1 of the paper. -/
def table : List (Nat × Nat) :=
  [(1, 3), (2, 73), (3, 6003), (4, 2318521), (5, 4132876803), (6, 32246907334993)]

end SquareWithoutZeros
