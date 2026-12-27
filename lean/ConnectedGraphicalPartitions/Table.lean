import PartitionLists.Program

/-!
# The table of the paper and the program that checks it

This file has no proofs. `check` is the program that the compiled `partition_values` runs.
-/

namespace ConnectedGraphicalPartitions

/-- The values `a(0), a(1), …, a(36)` of the table of the paper. -/
def table : List Nat :=
  [1, 1, 1, 3, 5, 10, 19, 35, 60, 106, 177, 290, 468, 738, 1148, 1763, 2665, 3973, 5884, 8591, 12451, 17869, 25465,
    35961, 50488, 70341, 97464, 134185, 183753, 250199, 339175, 457383, 614094, 820927, 1092895, 1449209, 1914512]

/-- The partitions of `2n` into at most `n + 1` parts that satisfy the inequalities of Erdős and Gallai. -/
def count (n : Nat) : Nat :=
  PartitionLists.count (fun l => decide (l.length ≤ n + 1) && PartitionLists.ineqs 0 l) (2 * n)

/-- The program gives the value of the table for each `n` from `1` to `k`. The paper needs `check 36`. -/
def check (k : Nat) : Bool := (List.range k).all fun i => count (i + 1) == table.getD (i + 1) 0

end ConnectedGraphicalPartitions
