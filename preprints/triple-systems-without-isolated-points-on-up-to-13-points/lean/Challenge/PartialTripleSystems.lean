import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Intervals

section

namespace PartialTripleSystems

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set of triangles of `G`, no two of which share two points. For the complete graph these are the partial
triple systems. -/
def System (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧
    ∀ s ∈ T, ∀ t ∈ T, ∀ x y, x ≠ y → x ∈ s → y ∈ s → x ∈ t → y ∈ t → s = t

omit [Fintype V] [DecidableEq V] in
/-- For the complete graph the triangles are the sets of three points. -/
theorem system_top (T : Finset (Finset V)) :
    System (⊤ : SimpleGraph V) T ↔ (∀ t ∈ T, t.card = 3) ∧
      ∀ s ∈ T, ∀ t ∈ T, ∀ x y, x ≠ y → x ∈ s → y ∈ s → x ∈ t → y ∈ t → s = t := by
  sorry

/-- A matching among the neighbours of `v`, as a set of disjoint pairs that are edges of `G`. -/
def Matching (G : SimpleGraph V) (v : V) (M : Finset (Finset V)) : Prop :=
  (∀ e ∈ M, G.IsNClique 2 e ∧ ∀ x ∈ e, G.Adj v x) ∧
    ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f

/-- `G` without the vertex `v` and without the edges of `M`. The vertex stays in the type, isolated. -/
def rest (G : SimpleGraph V) (v : V) (M : Finset (Finset V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ≠ v ∧ y ≠ v ∧ ∀ e ∈ M, ¬ (x ∈ e ∧ y ∈ e)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, fun e he h' => h.2.2.2 e he h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

open Classical in
/-- The number `s(G)`. -/
noncomputable def s (G : SimpleGraph V) : ℕ := (univ.filter fun T => System G T).card

open Classical in
/-- `s(G) = ∑ s((G - v) - M)`, over the matchings `M` among the neighbours of `v`. -/
theorem removal (G : SimpleGraph V) (v : V) :
    s G = ∑ M ∈ univ.filter (fun M => Matching G v M), s (rest G v M) := by
  sorry

end PartialTripleSystems

end

section

namespace PartialTripleSystems

open Finset

/-- A set of triples of points, no two of which share two points. -/
def Partial {V : Type*} (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, t.card = 3) ∧
    ∀ s ∈ T, ∀ t ∈ T, ∀ x y, x ≠ y → x ∈ s → y ∈ s → x ∈ t → y ∈ t → s = t

/-- Every point is covered. -/
def Covered {V : Type*} (T : Finset (Finset V)) : Prop := ∀ v, ∃ t ∈ T, v ∈ t

open Classical in
/-- The number of systems. -/
noncomputable def b (V : Type*) [Fintype V] : ℕ :=
  (univ.filter fun T : Finset (Finset V) => Partial T).card

open Classical in
/-- The number of systems that cover every point. -/
noncomputable def a (V : Type*) [Fintype V] : ℕ :=
  (univ.filter fun T : Finset (Finset V) => Partial T ∧ Covered T).card

/-- `b(n) = ∑ C(n, k) a(k)`, with `n` the number of points. -/
theorem binomial (V : Type*) [Fintype V] :
    b V = ∑ k ∈ range (Fintype.card V + 1), (Fintype.card V).choose k * a (Fin k) := by
  sorry

end PartialTripleSystems

end
