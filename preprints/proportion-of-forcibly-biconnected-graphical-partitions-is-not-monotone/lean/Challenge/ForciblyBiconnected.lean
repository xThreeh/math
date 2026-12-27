import Mathlib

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
/-- `F n`: the number of those that are forcibly connected. -/
noncomputable def F (n : ℕ) : ℕ := ((GP n).filter ForciblyConnected).card

end Forcibly

end

section

open Finset

namespace Forcibly

variable {V W : Type}

/-- A connected graph with at least three vertices and no cut vertex. -/
def Biconn (G : SimpleGraph V) : Prop :=
  3 ≤ Nat.card V ∧ G.Connected ∧ ∀ v, (G.induce {v}ᶜ).Connected

/-- Every simple graph with degree sequence `μ` is biconnected. -/
def ForciblyBiconnected (μ : YoungDiagram) : Prop := ∀ G, Realizes μ G → Biconn G

end Forcibly

end

section

open Finset

namespace Forcibly

/-- The number of forcibly biconnected partitions of `2n`. -/
noncomputable def F2 (n : ℕ) : ℕ := by
  classical exact ((GP n).filter ForciblyBiconnected).card

end Forcibly

end

section

namespace Forcibly

theorem F_eight : F 8 = 33 := by
  sorry

theorem F2_eight : F2 8 = 4 := by
  sorry

theorem F_nine : F 9 = 54 := by
  sorry

theorem F2_nine : F2 9 = 7 := by
  sorry

/-- The proportion goes up from `4/33` to `7/54`. -/
theorem ratio_up : (F2 8 : ℚ) / F 8 < (F2 9 : ℚ) / F 9 := by
  sorry

/-- The proportion of forcibly biconnected partitions among the forcibly connected ones is not
monotone decreasing. -/
theorem not_antitone : ¬ Antitone fun n : ℕ => (F2 n : ℚ) / F n := by
  sorry

end Forcibly

end
