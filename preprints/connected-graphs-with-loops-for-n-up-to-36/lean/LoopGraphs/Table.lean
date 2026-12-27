import PartitionLists.Program

/-!
# The table of the paper and the program that checks it

This file has no proofs. `check` is the program that the compiled `partition_values` runs.
-/

namespace LoopGraphs

/-- The values `a(0), a(1), …, a(36)` of the table of the paper. -/
def table : List Nat :=
  [1, 2, 2, 6, 11, 21, 37, 65, 110, 184, 300, 480, 756, 1173, 1792, 2707, 4039, 5958, 8712, 12613, 18107, 25781,
    36450, 51150, 71324, 98821, 136144, 186497, 254152, 344575, 465032, 624709, 835607, 1113063, 1476850, 1952133,
    2571019]

/-- The partitions of `2n` into at most `n + 1` parts, other than `2 + 2`, that satisfy the inequalities of Cairns and
Mendan. -/
def count (n : Nat) : Nat :=
  PartitionLists.count (fun l => decide (l.length ≤ n + 1) && l != [2, 2] && PartitionLists.ineqs 2 l) (2 * n)

/-- The program gives the value of the table for each `n` from `1` to `k`. The paper needs `check 36`. -/
def check (k : Nat) : Bool := (List.range k).all fun i => count (i + 1) == table.getD (i + 1) 0

end LoopGraphs
