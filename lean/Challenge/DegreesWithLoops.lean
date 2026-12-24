import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset

namespace DegreesWithLoops

section Graphs

variable {V : Type*} [Fintype V]

open Classical in
/-- The degree of `v`. A loop is counted twice. -/
noncomputable def deg (A : V → V → Prop) (v : V) : ℕ :=
  (∑ y, if A v y then 1 else 0) + if A v v then 1 else 0

/-- A loop can be moved to a vertex of the same or larger degree. The degrees do not change. -/
theorem move_loop {A : V → V → Prop} (hA : ∀ x y, A x y → A y x) {u v : V} (hv : A v v) (hu : ¬ A u u)
    (h : deg A v ≤ deg A u) :
    ∃ B : V → V → Prop, (∀ x y, B x y → B y x) ∧ (∀ x, deg B x = deg A x) ∧
      ∀ x, B x x ↔ x = u ∨ (A x x ∧ x ≠ v) := by
  sorry

end Graphs

/-- Some graph on `M` vertices with at most one loop at each has degrees `f 0, ..., f (M - 1)`. -/
def Realizable (M : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ A : Fin M → Fin M → Prop, (∀ x y, A x y → A y x) ∧ ∀ v, deg A v = f v

/-- If the degrees do not increase, the loops can be placed on the first `j` vertices, for some `j`. -/
theorem loops_first {M : ℕ} {f : ℕ → ℕ} (hf : Antitone f) (h : Realizable M f) :
    ∃ j, ∃ A : Fin M → Fin M → Prop, (∀ x y, A x y → A y x) ∧ (∀ v, deg A v = f v) ∧
      ∀ v : Fin M, A v v ↔ (v : ℕ) < j := by
  sorry

variable {μ : YoungDiagram}

/-- **The theorem of Cairns and Mendan.** The rows of `μ` are the parts of a partition of an even number, and
`μ.colLen 0` is the number of parts. -/
theorem cairns_mendan (μ : YoungDiagram) (he : Even μ.card) :
    Realizable (μ.colLen 0) μ.rowLen ↔ ∀ j, 1 ≤ j → j ≤ μ.colLen 0 →
      ∑ i ∈ range j, μ.rowLen i ≤ j * (j + 1) + ∑ i ∈ Ico j (μ.colLen 0), min (μ.rowLen i) j := by
  sorry

end DegreesWithLoops
