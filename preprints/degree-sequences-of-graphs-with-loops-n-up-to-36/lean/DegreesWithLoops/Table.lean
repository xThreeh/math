import PartitionLists.Program

/-!
# The table of the paper and the program that checks it

This file has no proofs. `check` is the program that the compiled `partition_values` runs.
-/

namespace DegreesWithLoops

/-- The values `a(0), a(1), …, a(36)` of the table of the paper. -/
def table : List Nat :=
  [0, 0, 1, 3, 7, 14, 28, 51, 91, 156, 260, 425, 680, 1068, 1654, 2524, 3802, 5668, 8350, 12190, 17634, 25306,
    36011, 50902, 71441, 99642, 138107, 190362, 260939, 355903, 482975, 652422, 877394, 1174986, 1567065, 2081872,
    2755491]

/-- The partitions of `2n` that fail some inequality of Cairns and Mendan. -/
def count (n : Nat) : Nat := PartitionLists.count (fun l => !PartitionLists.ineqs 2 l) (2 * n)

/-- The program gives the value of the table for each `n` from `0` to `k - 1`. The paper needs `check 37`. -/
def check (k : Nat) : Bool := (List.range k).all fun n => count n == table.getD n 0

end DegreesWithLoops
