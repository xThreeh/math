import Mathlib

section

open Finset

namespace GraphicalPartitionsFormula

/-- The partitions of `2n` with at least `n + 2` parts are counted by `∑_{j < n-1} p(j)`,
that is `A000070(n-2)`. -/
theorem card_many_parts (n : ℕ) :
    (univ.filter (fun p : Nat.Partition (2 * n) => n + 2 ≤ p.parts.card)).card =
      ∑ j ∈ range (n - 1), Fintype.card (Nat.Partition j) := by
  sorry

end GraphicalPartitionsFormula

end

section

open Finset SimpleGraph

namespace GraphicalPartitionsFormula

/-- The multiset of the degrees of a graph. -/
noncomputable def degs {V : Type} [Fintype V] (G : SimpleGraph V) : Multiset ℕ :=
  (univ : Finset V).val.map fun v => (G.neighborSet v).ncard

/-- The parts of `p` are the degrees of a simple graph. -/
def Graphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ G : SimpleGraph (Fin p.parts.card), degs G = p.parts

/-- The parts of `p` are the degrees of a connected simple graph. -/
def ConnGraphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ G : SimpleGraph (Fin p.parts.card), degs G = p.parts ∧ G.Connected

/-- `s` is the multiset of degrees of a forest. -/
def ForestDegrees (s : Multiset ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), degs G = s ∧ G.IsAcyclic

/-- Positive integers with sum `2n`, at least `n + 1` of them, are the degrees of a forest. -/
theorem exists_forest (n : ℕ) (s : Multiset ℕ) (hpos : ∀ i ∈ s, 0 < i) (hsum : s.sum = 2 * n)
    (hcard : n + 1 ≤ s.card) : ForestDegrees s := by
  sorry

theorem ForestDegrees.graphical {N : ℕ} {p : Nat.Partition N} (h : ForestDegrees p.parts) :
    Graphical p := by
  sorry

/-- For `n ≥ 1`, a graphical partition of `2n` is connected graphical if and only if it has at most
`n + 1` parts. -/
theorem connGraphical_iff {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (2 * n)) (hp : Graphical p) :
    ConnGraphical p ↔ p.parts.card ≤ n + 1 := by
  sorry

open Classical in
/-- For `n ≥ 1`, all but `p(0) + p(1) + ... + p(n-2)` of the graphical partitions of `2n` are
connected graphical. -/
theorem card_graphical (n : ℕ) (hn : 1 ≤ n) :
    (univ.filter fun p : Nat.Partition (2 * n) => Graphical p).card =
      (univ.filter fun p : Nat.Partition (2 * n) => ConnGraphical p).card +
        ∑ j ∈ range (n - 1), Fintype.card (Nat.Partition j) := by
  sorry

end GraphicalPartitionsFormula

end

section

open Finset Real Asymptotics Filter

namespace GraphicalPartitionsFormula

open Classical in
/-- The number of graphical partitions of `2n`. -/
noncomputable def g (n : ℕ) : ℕ := (univ.filter fun p : Nat.Partition (2 * n) => Graphical p).card

open Classical in
/-- The number of connected graphical partitions of `2n`. -/
noncomputable def a (n : ℕ) : ℕ := (univ.filter fun p : Nat.Partition (2 * n) => ConnGraphical p).card

/-- The proportion of the graphical partitions of `2n` that are not connected graphical is
`O(n ^ (3/2) exp (-(2 - √2) π √(n/3)))`. -/
theorem proportion : (fun n : ℕ => ((g n : ℝ) - a n) / g n) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * exp (-((2 - √2) * π * √(n / 3))) := by
  sorry

end GraphicalPartitionsFormula

end
