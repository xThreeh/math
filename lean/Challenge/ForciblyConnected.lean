import Mathlib

/-!
# Almost no graphical partition is forcibly connected: the statements

This file holds the definitions and the statements of the paper, without proofs. The proofs are in
`ForciblyConnected`. Comparator checks that they prove exactly these statements.

A partition is a Young diagram: `rowLen i` is its part with index `i` (from 0), and `colLen 0` is
its number of parts.
-/

open Finset

namespace Forcibly

/-- The degrees of `G` are the parts of `μ`. -/
def Realizes (μ : YoungDiagram) (G : SimpleGraph (Fin (μ.colLen 0))) : Prop :=
  ∀ v, (G.neighborSet v).ncard = μ.rowLen v

/-- `μ` is the degree sequence of a simple graph without isolated vertices. -/
def Graphical (μ : YoungDiagram) : Prop := ∃ G, Realizes μ G

/-- Every simple graph with degree sequence `μ` is connected. -/
def ForciblyConnected (μ : YoungDiagram) : Prop := ∀ G, Realizes μ G → G.Connected

/-- There are finitely many partitions of `N`. -/
theorem finite_card (N : ℕ) : {μ : YoungDiagram | μ.card = N}.Finite := sorry

open Classical in
/-- The partitions of `N`. -/
noncomputable def Parts (N : ℕ) : Finset YoungDiagram := (finite_card N).toFinset

open Classical in
/-- The graphical partitions of `2n`. -/
noncomputable def GP (n : ℕ) : Finset YoungDiagram := (Parts (2 * n)).filter Graphical

open Classical in
/-- `A n`: the number of graphical partitions of `2n`. -/
noncomputable def A (n : ℕ) : ℕ := (GP n).card

open Classical in
/-- `F n`: the number of those that are forcibly connected. -/
noncomputable def F (n : ℕ) : ℕ := ((GP n).filter ForciblyConnected).card

open Real Filter Topology

/-- The theorem of the paper: `F(n) ≤ A(n) - A(n-1) ≤ C (log n / √n) A(n)`. -/
theorem main :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (F n : ℝ) ≤ (A n : ℝ) - A (n - 1) ∧
      (A n : ℝ) - A (n - 1) ≤ C * (log n / √n) * A n := sorry

/-- `A(n-1) / A(n) → 1`. -/
theorem ratio_tendsto : Tendsto (fun n : ℕ => (A (n - 1) : ℝ) / A n) atTop (𝓝 1) := sorry

/-- Wang's conjecture: `F(n) / A(n) → 0`. -/
theorem wang_conjecture : Tendsto (fun n : ℕ => (F n : ℝ) / A n) atTop (𝓝 0) := sorry

end Forcibly
