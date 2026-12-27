import PartitionLists.Program

/-!
# The table of the paper and the program that checks it

This file has no proofs. `check` is the program that the compiled `partition_values` runs.
-/

namespace ForcedSplits

/-- Some way to take from `l`, for each value, some of its copies to the end of `a` and the others to the end of `b`,
gives lists that `test` accepts. A value of at least `t` is never taken to `a`, and `a` never gets more than `t`
elements. The first argument bounds the number of steps; the length of `l` is enough. -/
def search (test : List Nat → List Nat → Bool) (t : Nat) : Nat → List Nat → List Nat → List Nat → Bool
  | _, [], a, b => test a b
  | 0, _ :: _, _, _ => false
  | f + 1, v :: r, a, b =>
    let c := (v :: r).count v
    let top := if v < t then min c (t - a.length) else 0
    (List.range (top + 1)).any fun j =>
      search test t f (r.filter (· != v)) (a ++ List.replicate j v) (b ++ List.replicate (c - j) v)

/-- The test of Erdős and Gallai: the sum is even and the inequalities hold for the numbers, largest first. -/
def graphical (w : List Nat) : Bool :=
  PartitionLists.total w % 2 == 0 && PartitionLists.ineqs 0 (w.mergeSort fun x y => decide (x ≥ y))

/-- The partition `l`, largest first, is graphical and is not the union of two graphical lists `a` and `b`, with at
least two elements in `a` and room for a vertex of largest degree and its neighbors in `b`. -/
def forced (l : List Nat) : Bool :=
  let m := l.headD 0
  let L := l.length
  graphical l && !search (fun a b => decide (2 ≤ a.length) && decide (a.length + m + 1 ≤ L) && graphical a &&
    graphical b) (L - m - 1) L l [] []

/-- The values `a(0), a(1), …, a(40)` of the table of the paper. -/
def table : List Nat :=
  [1, 1, 1, 3, 4, 8, 13, 21, 33, 54, 81, 124, 187, 273, 404, 586, 841, 1189, 1703, 2359, 3308, 4554, 6296, 8561,
    11690, 15748, 21279, 28453, 38000, 50389, 66843, 87921, 115557, 151184, 197182, 256347, 332251, 429154, 552836,
    710484, 909945]

/-- The partitions of `2n` that `forced` accepts. -/
def count (n : Nat) : Nat := PartitionLists.count forced (2 * n)

/-- The program gives the value of the table for each `n` from `1` to `k`. The paper needs `check 40`. -/
def check (k : Nat) : Bool := (List.range k).all fun i => count (i + 1) == table.getD (i + 1) 0

end ForcedSplits
