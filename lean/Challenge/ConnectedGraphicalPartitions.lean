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

end ConnectedGraphicalPartitions
