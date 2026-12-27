import Mathlib
import Mathlib.Combinatorics.SimpleGraph.Circulant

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

namespace LoopGraphs

open Classical in
/-- The degree of `v` in the graph `G` with loops at the vertices of `L`. -/
noncomputable def ldeg {V : Type} (G : SimpleGraph V) (L : Set V) (v : V) : ℕ :=
  (G.neighborSet v).ncard + if v ∈ L then 2 else 0

/-- The parts of `p` are the degrees of a graph with at most one loop at each vertex. -/
def LoopGraphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ (G : SimpleGraph (Fin p.parts.card)) (L : Set (Fin p.parts.card)),
    (univ : Finset (Fin p.parts.card)).val.map (ldeg G L) = p.parts

/-- The parts of `p` are the degrees of a connected graph with at most one loop at each vertex. -/
def ConnLoopGraphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ (G : SimpleGraph (Fin p.parts.card)) (L : Set (Fin p.parts.card)),
    (univ : Finset (Fin p.parts.card)).val.map (ldeg G L) = p.parts ∧ G.Connected

/-- For `n ≥ 1`, a partition of `2n` that is realized by a graph with loops is realized by a
connected one if and only if it has at most `n + 1` parts and is not `2 + 2`. -/
theorem connLoopGraphical_iff {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (2 * n))
    (hp : LoopGraphical p) :
    ConnLoopGraphical p ↔ p.parts.card ≤ n + 1 ∧ p.parts ≠ {2, 2} := by
  sorry

open Classical in
/-- For `n ≥ 3`, all but `p(0) + p(1) + ... + p(n-2)` of the partitions of `2n` that are realized by
a graph with loops are realized by a connected one. -/
theorem card_loopGraphical (n : ℕ) (hn : 3 ≤ n) :
    (univ.filter fun p : Nat.Partition (2 * n) => LoopGraphical p).card =
      (univ.filter fun p : Nat.Partition (2 * n) => ConnLoopGraphical p).card +
        ∑ j ∈ range (n - 1), Fintype.card (Nat.Partition j) := by
  sorry


/-! ### The table of the paper -/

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

open Classical in
/-- **The table.** If the program `check 36` returns `true`, the number of partitions of `2n` that are the degrees of a
connected graph with at most one loop at each vertex is the value of the table for `1 ≤ n ≤ 36`. The compiled program
`partition_values` ran it and it returned `true`. -/
theorem values (h : check 36 = true) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 36) :
    (univ.filter fun p : Nat.Partition (2 * n) => ConnLoopGraphical p).card = table.getD n 0 := by
  sorry

end LoopGraphs
