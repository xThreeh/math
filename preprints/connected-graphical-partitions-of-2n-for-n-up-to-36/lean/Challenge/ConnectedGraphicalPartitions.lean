import Mathlib

/-! ### The programs that count partitions -/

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


open Finset SimpleGraph

namespace ConnectedGraphicalPartitions

/-- The multiset of the degrees of a graph. -/
noncomputable def degs {V : Type} [Fintype V] (G : SimpleGraph V) : Multiset ℕ :=
  (univ : Finset V).val.map fun v => (G.neighborSet v).ncard

/-- The parts of `p` are the degrees of a simple graph. -/
def Graphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ G : SimpleGraph (Fin p.parts.card), degs G = p.parts

/-- The parts of `p` are the degrees of a connected simple graph. -/
def ConnGraphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ G : SimpleGraph (Fin p.parts.card), degs G = p.parts ∧ G.Connected

/-- For `n ≥ 1`, a graphical partition of `2n` is connected graphical if and only if it has at most
`n + 1` parts. -/
theorem connGraphical_iff {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (2 * n)) (hp : Graphical p) :
    ConnGraphical p ↔ p.parts.card ≤ n + 1 := by
  sorry

/-- The part of `p` with index `i` in decreasing order, from 0. It is 0 when there are no more parts. -/
def part {N : ℕ} (p : Nat.Partition N) (i : ℕ) : ℕ := (p.parts.sort (· ≥ ·)).getD i 0

/-- The inequalities of Erdős and Gallai: for `1 ≤ k ≤ L`, where `L` is the number of parts, the sum of the first `k` parts
is at most `k(k-1)` plus the sum of `min(d, k)` over the other parts `d`. -/
def ErdosGallai {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∀ k, 1 ≤ k → k ≤ p.parts.card →
    ∑ i ∈ range k, part p i ≤ k * (k - 1) + ∑ i ∈ Ico k p.parts.card, min (part p i) k

section
variable {N : ℕ} (p : Nat.Partition N)

/-- The theorem of Erdős and Gallai for the parts of a partition of an even number. -/
theorem graphical_iff_erdosGallai (hN : Even N) : Graphical p ↔ ErdosGallai p := by
  sorry

end

/-- For `n ≥ 1`, a partition of `2n` is connected graphical if and only if it has at most `n + 1` parts and satisfies the
inequalities of Erdős and Gallai. -/
theorem connGraphical_iff_erdosGallai {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (2 * n)) :
    ConnGraphical p ↔ p.parts.card ≤ n + 1 ∧ ErdosGallai p := by
  sorry

open Classical in
/-- The number of connected graphical partitions of `2n` is the number of partitions of `2n` into at most `n + 1` parts that
satisfy the inequalities of Erdős and Gallai. -/
theorem card_connGraphical {n : ℕ} (hn : 1 ≤ n) :
    ((univ : Finset (Nat.Partition (2 * n))).filter fun p => ConnGraphical p).card =
      (univ.filter fun p : Nat.Partition (2 * n) => p.parts.card ≤ n + 1 ∧ ErdosGallai p).card := by
  sorry


/-! ### The table of the paper -/

/-- The values `a(0), a(1), …, a(36)` of the table of the paper. -/
def table : List Nat :=
  [1, 1, 1, 3, 5, 10, 19, 35, 60, 106, 177, 290, 468, 738, 1148, 1763, 2665, 3973, 5884, 8591, 12451, 17869, 25465,
    35961, 50488, 70341, 97464, 134185, 183753, 250199, 339175, 457383, 614094, 820927, 1092895, 1449209, 1914512]

/-- The partitions of `2n` into at most `n + 1` parts that satisfy the inequalities of Erdős and Gallai. -/
def count (n : Nat) : Nat :=
  PartitionLists.count (fun l => decide (l.length ≤ n + 1) && PartitionLists.ineqs 0 l) (2 * n)

/-- The program gives the value of the table for each `n` from `1` to `k`. The paper needs `check 36`. -/
def check (k : Nat) : Bool := (List.range k).all fun i => count (i + 1) == table.getD (i + 1) 0

open Classical in
/-- **The table.** If the program `check 36` returns `true`, the number of connected graphical partitions of `2n` is
the value of the table for `1 ≤ n ≤ 36`. The compiled program `partition_values` ran it and it returned `true`. -/
theorem values (h : check 36 = true) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 36) :
    (univ.filter fun p : Nat.Partition (2 * n) => ConnGraphical p).card = table.getD n 0 := by
  sorry

end ConnectedGraphicalPartitions
