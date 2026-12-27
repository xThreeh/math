import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Forcibly connected graphical partitions, exact formula: the statement

This file holds the definitions and the statement, without proofs. The proofs are in `ForcedFormula`. Comparator
checks that they prove exactly this statement.

A partition is a Young diagram: `rowLen i` is its part with index `i` (from 0), and `colLen 0` is its number of parts.
-/

section

open Finset

namespace Forcibly

/-- `G` has the parts of `μ` as its degrees (no isolated vertices, since rows below `colLen 0` are positive). -/
def Realizes (μ : YoungDiagram) (G : SimpleGraph (Fin (μ.colLen 0))) : Prop :=
  ∀ v, (G.neighborSet v).ncard = μ.rowLen v

/-- `μ` is the degree sequence of a simple graph without isolated vertices. -/
def Graphical (μ : YoungDiagram) : Prop := ∃ G, Realizes μ G

/-- Every simple graph with degree sequence `μ` is connected. -/
def ForciblyConnected (μ : YoungDiagram) : Prop := ∀ G, Realizes μ G → G.Connected

/-- Partitions of `N`, as a finite set of diagrams. -/
theorem finite_card (N : ℕ) : {μ : YoungDiagram | μ.card = N}.Finite := by
  sorry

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

end Forcibly

end

section

open Finset

namespace Forcibly

/-- The number of parts equal to 1. -/
def ones (μ : YoungDiagram) : ℕ := μ.colLen 0 - μ.colLen 1

/-- Graphical partitions of `2n` with at most one part equal to 1 that are not forcibly connected. -/
noncomputable def N (n : ℕ) : ℕ := by
  classical exact ((GP n).filter fun l => ones l ≤ 1 ∧ ¬ ForciblyConnected l).card

open Classical in
/-- **Exact formula.** For `n ≥ 2` the graphical partitions of `2n` are the forcibly connected ones, one for each
graphical partition of `2(n-1)`, and those with at most one part 1 that are not forcibly connected. -/
theorem F_formula (n : ℕ) (hn : 2 ≤ n) : F n + A (n - 1) + N n = A n := by
  sorry

end Forcibly

end
