/-!
# The programs that count partitions

This file has no proofs and imports nothing, so that the compiled program `partition_values` uses only it. The
proofs that these programs count what they should are in `PartitionLists.Lists` and in the files `Values` of each
library.

A partition is a list of positive numbers, largest first.
-/

namespace PartitionLists

/-- The sum of a list. It is written out, and not `List.sum`, so that the same instances are used with and without
Mathlib. -/
def total : List Nat → Nat
  | [] => 0
  | x :: l => x + total l

/-- The sum of `f i` for `i < k`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumBelow f k + f k

/-- `cnt P acc m t` counts the partitions `r` of `m` with parts at most `t` such that `P` accepts `acc.reverse ++ r`.
The partitions are made one at a time and not kept. -/
def cnt (P : List Nat → Bool) (acc : List Nat) (m t : Nat) : Nat :=
  match m with
  | 0 => if P acc.reverse then 1 else 0
  | m + 1 => sumBelow (fun i => cnt P ((i + 1) :: acc) (m - i) (i + 1)) (min (m + 1) t)
termination_by m
decreasing_by omega

/-- The number of partitions of `m` that `P` accepts. -/
def count (P : List Nat → Bool) (m : Nat) : Nat := cnt P [] m m

/-- The inequality with index `k + 1` holds: the sum of the first `k + 1` parts is at most `(k + 1) (k + c)` plus the
sum of `min (d, k + 1)` over the other parts `d`. For `c = 0` these are the inequalities of Erdős and Gallai, and for
`c = 2` those of Cairns and Mendan for graphs with loops. -/
def ineq (c : Nat) (l : List Nat) (k : Nat) : Bool :=
  decide (total (l.take (k + 1)) ≤ (k + 1) * (k + c) + total ((l.drop (k + 1)).map (fun d => min d (k + 1))))

/-- All the inequalities with index `1, …, l.length`. -/
def ineqs (c : Nat) (l : List Nat) : Bool := (List.range l.length).all (ineq c l)

end PartitionLists
