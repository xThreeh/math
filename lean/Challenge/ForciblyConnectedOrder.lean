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
/-- `A n`: the number of graphical partitions of `2n`. -/
noncomputable def A (n : ℕ) : ℕ := (GP n).card

open Classical in
/-- `F n`: the number of those that are forcibly connected. -/
noncomputable def F (n : ℕ) : ℕ := ((GP n).filter ForciblyConnected).card

end Forcibly

end

section

open Finset Real Filter Topology

namespace Forcibly

/-- The fraction of forcibly connected partitions is at most a constant over `√n`. -/
theorem fraction_le : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (F n : ℝ) / A n ≤ C / √n := by
  sorry

end Forcibly

end

section

open Finset

namespace Forcibly

open Classical in
/-- Forcibly connected partitions of `2 n` with exactly `k` parts. -/
noncomputable def FParts (n k : ℕ) : Finset YoungDiagram :=
  (GP n).filter fun μ => μ.colLen 0 = k ∧ ForciblyConnected μ

/-- With `k ≥ 3` parts and size `k (k - 1) - 2 j`, `2 j ≤ k`, the count is `A j`. -/
theorem card_parts_eq {n k j : ℕ} (hk : 3 ≤ k) (hj : 2 * j ≤ k) (hn : 2 * n + 2 * j = k * (k - 1)) :
    (FParts n k).card = A j := by
  sorry

/-- The end of Wang's third conjecture: with `k` parts, along the sizes
`k (k - 1) - 2 j` for `2 j ≤ k`, the count does not go up when the size grows by 2. -/
theorem conjecture_three_end {n k : ℕ} (hk : 3 ≤ k) (h1 : k * (k - 1) ≤ 2 * n + k)
    (h2 : 2 * (n + 1) ≤ k * (k - 1)) : (FParts (n + 1) k).card ≤ (FParts n k).card := by
  sorry

end Forcibly

end

section

open Finset Real Filter

namespace Forcibly

/-- **Exact order** of the proportion of forcibly connected partitions. -/
theorem exact_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c / √n ≤ (F n : ℝ) / A n ∧ (F n : ℝ) / A n ≤ C / √n := by
  sorry

/-- The proportion falls over long steps: it is smaller at every `m ≥ K * n` than at `n`. -/
theorem falls_eventually : ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m, K * n ≤ m →
    (F m : ℝ) / A m < (F n : ℝ) / A n := by
  sorry

end Forcibly

end

section

open Finset

namespace Forcibly

open Classical in
/-- Forcibly connected partitions of `2 n` with largest part `n - j`. -/
noncomputable def FLarge (n j : ℕ) : Finset YoungDiagram :=
  (GP n).filter fun μ => μ.rowLen 0 + j = n ∧ ForciblyConnected μ

/-- With `3 j ≤ n`, the count for largest part `n - j` does not depend on `n`. -/
theorem largest_stable {n j : ℕ} (hn : 1 ≤ n) (hj : 3 * j ≤ n) :
    (FLarge n j).card = (FLarge (n + 1) j).card := by
  sorry

/-- The last third of Wang's seventh conjecture: for `3 (j + 1) ≤ n`, fewer forcibly connected
partitions of `2 n` have largest part `n - j` than largest part `n - (j + 1)`. -/
theorem conjecture_seven_end {n j : ℕ} (hj : 3 * (j + 1) ≤ n) :
    (FLarge n j).card < (FLarge n (j + 1)).card := by
  sorry

end Forcibly

end
