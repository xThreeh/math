import Mathlib

/-!
# Forcibly connected degree sequences and splits

A multiset of numbers is graphical if it is the multiset of degrees of a simple graph, and forcibly
connected if every simple graph with those degrees is connected. A nonempty multiset is forcibly
connected if and only if it is not the sum of two nonempty graphical multisets.
-/

open Finset SimpleGraph

namespace ForcedSplits

/-- The multiset of the degrees of a finite graph. -/
noncomputable def degs {V : Type} [Fintype V] (G : SimpleGraph V) : Multiset ℕ :=
  (univ : Finset V).val.map fun v => (G.neighborSet v).ncard

/-- `s` is the multiset of the degrees of a simple graph. -/
def Graphical (s : Multiset ℕ) : Prop := ∃ (k : ℕ) (G : SimpleGraph (Fin k)), degs G = s

/-- Every simple graph with degrees `s` is connected. -/
def ForciblyConnected (s : Multiset ℕ) : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin k)), degs G = s → G.Connected

theorem degs_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : degs G = degs H := by
  have h : ∀ v, (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := fun v => by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (e.mapNeighborSet v)
  unfold degs
  simp only [h]
  have h2 := congrArg Finset.val (Finset.map_univ_equiv e.toEquiv)
  rw [Finset.map_val] at h2
  rw [← h2, Multiset.map_map]
  rfl

/-- A graph on any finite type can be moved to `Fin k`. -/
theorem exists_fin {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ (k : ℕ) (H : SimpleGraph (Fin k)), Nonempty (G ≃g H) :=
  ⟨_, G.map (Fintype.equivFin V).toEmbedding, ⟨Iso.map (Fintype.equivFin V) G⟩⟩

theorem graphical_degs {V : Type} [Fintype V] (G : SimpleGraph V) : Graphical (degs G) := by
  obtain ⟨k, H, ⟨e⟩⟩ := exists_fin G
  exact ⟨k, H, (degs_iso e).symm⟩

theorem degs_sum {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    degs (G ⊕g H) = degs G + degs H := by
  have h1 : ∀ v, ((G ⊕g H).neighborSet (Sum.inl v)).ncard = (G.neighborSet v).ncard := fun v => by
    rw [← Set.ncard_image_of_injective _ (Sum.inl_injective (α := V) (β := W))]
    congr 1
    ext x; cases x <;> simp
  have h2 : ∀ v, ((G ⊕g H).neighborSet (Sum.inr v)).ncard = (H.neighborSet v).ncard := fun v => by
    rw [← Set.ncard_image_of_injective _ (Sum.inr_injective (α := V) (β := W))]
    congr 1
    ext x; cases x <;> simp
  unfold degs
  rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, h1, h2]

/-- The degrees of a graph split between a set closed under adjacency and its complement. -/
theorem degs_split {V : Type} [Fintype V] (G : SimpleGraph V) (C : Set V) [DecidablePred (· ∈ C)]
    (hC : ∀ x y, G.Adj x y → (x ∈ C ↔ y ∈ C)) :
    degs (G.induce C) + degs (G.induce (Cᶜ : Set V)) = degs G := by
  have key : ∀ (D : Set V) [DecidablePred (· ∈ D)], (∀ x y, G.Adj x y → (x ∈ D ↔ y ∈ D)) →
      degs (G.induce D) = (univ.filter (· ∈ D)).val.map fun v => (G.neighborSet v).ncard := by
    intro D _ hD
    have h1 : ∀ v : D, ((G.induce D).neighborSet v).ncard = (G.neighborSet v.1).ncard := by
      intro v
      rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ D)))]
      congr 1
      ext x
      simp only [Set.mem_image, mem_neighborSet, comap_adj, Function.Embedding.subtype_apply]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx => ⟨⟨x, (hD _ _ hx).1 v.2⟩, hx, rfl⟩⟩
    unfold degs
    simp only [h1]
    have h2 : (univ : Finset D).map (Function.Embedding.subtype (· ∈ D)) = univ.filter (· ∈ D) := by
      ext x; simp
    rw [← h2, Finset.map_val, Multiset.map_map]
    rfl
  rw [key C hC, key (Cᶜ : Set V) fun x y h => not_congr (hC x y h), ← Multiset.map_add]
  unfold degs
  congr 1
  simp only [Finset.filter_val, Set.mem_compl_iff]
  exact Multiset.filter_add_not _ _

/-- A nonempty multiset is forcibly connected if and only if it is not the sum of two nonempty
graphical multisets. -/
theorem forciblyConnected_iff {s : Multiset ℕ} (hs : s ≠ 0) :
    ForciblyConnected s ↔ ¬ ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ a + b = s ∧ Graphical a ∧ Graphical b := by
  classical
  constructor
  · rintro h ⟨a, b, ha, hb, rfl, ⟨i, G, rfl⟩, ⟨j, H, rfl⟩⟩
    obtain ⟨k, K, ⟨e⟩⟩ := exists_fin (G ⊕g H)
    have hc := e.connected_iff.2 (h k K (by rw [← degs_iso e, degs_sum]))
    obtain ⟨x⟩ : Nonempty (Fin i) := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      exact ha (by simp [degs])
    obtain ⟨y⟩ : Nonempty (Fin j) := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      exact hb (by simp [degs])
    have stay : ∀ u v, (G ⊕g H).Reachable u v → u.isLeft → v.isLeft := by
      rintro u v ⟨w⟩
      induction w with
      | nil => exact id
      | @cons u v w h _ ih =>
        intro hu
        refine ih ?_
        cases u <;> cases v <;> simp_all
    simpa using stay _ _ (hc.preconnected (Sum.inl x) (Sum.inr y)) rfl
  · intro h k G hG
    by_contra hc
    have : Nonempty (Fin k) := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      exact hs (by rw [← hG]; simp [degs])
    obtain ⟨v, w, hvw⟩ : ∃ v w, ¬ G.Reachable v w := by
      by_contra hall
      push Not at hall
      exact hc ⟨hall⟩
    let C : Set (Fin k) := {x | G.Reachable v x}
    refine h ⟨degs (G.induce C), degs (G.induce (Cᶜ : Set (Fin k))), ?_, ?_, ?_,
      graphical_degs _, graphical_degs _⟩
    · intro h0
      have h1 := Multiset.map_eq_zero.1 h0
      have : (⟨v, Reachable.refl v⟩ : C) ∈ (univ : Finset C).val := by simp
      rw [h1] at this
      exact absurd this (Multiset.notMem_zero _)
    · intro h0
      have h1 := Multiset.map_eq_zero.1 h0
      have : (⟨w, hvw⟩ : (Cᶜ : Set (Fin k))) ∈ (univ : Finset (Cᶜ : Set (Fin k))).val := by simp
      rw [h1] at this
      exact absurd this (Multiset.notMem_zero _)
    · rw [← hG]
      exact degs_split G C fun x y hxy =>
        ⟨fun hx => hx.trans hxy.reachable, fun hy => hy.trans hxy.symm.reachable⟩

end ForcedSplits
