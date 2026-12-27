import Mathlib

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

end ConnectedGraphicalPartitions
