import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card

/-! # Labeled graphs with a given number of triangles, by their isolated vertices -/

namespace OneTriangle

open Finset

/-- The number of triangles. -/
noncomputable def triangles {V : Type*} (G : SimpleGraph V) : ℕ := (G.cliqueSet 3).ncard

/-- No vertex is isolated. -/
def Covered {V : Type*} (G : SimpleGraph V) : Prop := ∀ v, ∃ w, G.Adj v w

open Classical in
/-- Graphs on `V` with `m` triangles. -/
noncomputable def a (m : ℕ) (V : Type*) [Fintype V] : ℕ :=
  (univ.filter fun G : SimpleGraph V => triangles G = m).card

open Classical in
/-- Graphs on `V` with `m` triangles and no isolated vertex. -/
noncomputable def c (m : ℕ) (V : Type*) [Fintype V] : ℕ :=
  (univ.filter fun G : SimpleGraph V => triangles G = m ∧ Covered G).card

theorem triangles_map {V W : Type*} (f : V ↪ W) (G : SimpleGraph V) :
    triangles (G.map f) = triangles G := by
  unfold triangles
  rw [SimpleGraph.cliqueSet_map (by norm_num)]
  exact Set.ncard_image_of_injective _ (Finset.map_injective f)

theorem c_congr (m : ℕ) {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) : c m V = c m W := by
  classical
  refine card_equiv e.simpleGraph fun G => ?_
  have h1 : e.simpleGraph G = G.map e.toEmbedding := by
    ext x y
    simp only [Equiv.simpleGraph_apply, SimpleGraph.comap_adj, SimpleGraph.map_adj]
    constructor
    · intro h; exact ⟨_, _, h, by simp, by simp⟩
    · rintro ⟨u, v, h, rfl, rfl⟩; simpa using h
  have h2 : Covered (e.simpleGraph G) ↔ Covered G := by
    simp only [Covered, Equiv.simpleGraph_apply, SimpleGraph.comap_adj]
    constructor
    · intro h v
      obtain ⟨w, hw⟩ := h (e v)
      exact ⟨e.symm w, by simpa using hw⟩
    · intro h v
      obtain ⟨w, hw⟩ := h (e.symm v)
      exact ⟨e w, by simpa using hw⟩
  simp only [mem_filter, mem_univ, true_and, h2]
  rw [h1, triangles_map]

open Classical in
/-- The graphs whose vertices of positive degree are those of `S`. -/
theorem card_support (m : ℕ) {V : Type*} [Fintype V] (S : Finset V) :
    (univ.filter fun G : SimpleGraph V => triangles G = m ∧ ∀ v, v ∈ S ↔ ∃ w, G.Adj v w).card =
      c m S := by
  symm
  refine card_bij (fun H _ => H.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro H hH
    simp only [mem_filter, mem_univ, true_and] at hH ⊢
    refine ⟨by rw [triangles_map]; exact hH.1, fun v => ⟨fun hv => ?_, ?_⟩⟩
    · obtain ⟨w, hw⟩ := hH.2 ⟨v, hv⟩
      exact ⟨w, (SimpleGraph.map_adj _ _ _ _).2 ⟨_, _, hw, rfl, rfl⟩⟩
    · rintro ⟨w, hw⟩
      obtain ⟨x, y, _, rfl, _⟩ := (SimpleGraph.map_adj _ _ _ _).1 hw
      exact x.2
  · intro H _ K _ h
    exact SimpleGraph.map_injective _ h
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    have e : (G.comap (Function.Embedding.subtype (· ∈ S))).map (Function.Embedding.subtype _) = G := by
      ext x y
      simp only [SimpleGraph.map_adj, SimpleGraph.comap_adj]
      constructor
      · rintro ⟨u, v, h, rfl, rfl⟩; exact h
      · intro h
        exact ⟨⟨x, (hG.2 x).2 ⟨y, h⟩⟩, ⟨y, (hG.2 y).2 ⟨x, h.symm⟩⟩, h, rfl, rfl⟩
    refine ⟨G.comap (Function.Embedding.subtype _), ?_, e⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨by rw [← triangles_map (Function.Embedding.subtype (· ∈ S)), e]; exact hG.1, fun v => ?_⟩
    obtain ⟨w, hw⟩ := (hG.2 v).1 v.2
    exact ⟨⟨w, (hG.2 w).2 ⟨v, hw.symm⟩⟩, hw⟩

/-- `a(n) = ∑ C(n, k) c(k)`, with `n` the number of vertices. -/
theorem binomial (m : ℕ) (V : Type*) [Fintype V] :
    a m V = ∑ k ∈ range (Fintype.card V + 1), (Fintype.card V).choose k * c m (Fin k) := by
  classical
  have h := card_eq_sum_card_fiberwise (s := univ.filter fun G : SimpleGraph V => triangles G = m)
    (t := (univ : Finset V).powerset) (f := fun G => univ.filter fun v => ∃ w, G.Adj v w)
    (fun G _ => by simp)
  have h' : ∀ S ∈ (univ : Finset V).powerset,
      ((univ.filter fun G : SimpleGraph V => triangles G = m).filter
        fun G => (univ.filter fun v => ∃ w, G.Adj v w) = S).card = c m (Fin S.card) := by
    intro S _
    rw [← c_congr m S.equivFin, ← card_support, filter_filter]
    refine congrArg card ?_
    ext G
    simp only [mem_filter, mem_univ, true_and, Finset.ext_iff]
    exact and_congr_right fun _ => forall_congr' fun v => Iff.comm
  rw [sum_congr rfl h', sum_powerset_apply_card (fun k => c m (Fin k))] at h
  rw [a]
  convert h using 1
  simp [Finset.card_univ]

end OneTriangle
