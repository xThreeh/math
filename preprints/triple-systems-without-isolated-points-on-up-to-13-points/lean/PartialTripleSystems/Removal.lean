import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Powerset

/-! # Partial triple systems: the removal of a point -/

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
  refine and_congr_left fun _ => forall₂_congr fun t _ => ?_
  rw [SimpleGraph.isNClique_iff]
  exact and_iff_right (by intro x _ y _ h; exact h)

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

/-- The sides opposite to `v` of the triangles through `v`. -/
def sides (v : V) (T : Finset (Finset V)) : Finset (Finset V) :=
  (T.filter fun t => v ∈ t).image fun t => t.erase v

omit [Fintype V] in
theorem mem_sides {v : V} {T : Finset (Finset V)} {e : Finset V} :
    e ∈ sides v T ↔ v ∉ e ∧ insert v e ∈ T := by
  simp only [sides, mem_image, mem_filter]
  constructor
  · rintro ⟨t, ⟨ht, hv⟩, rfl⟩
    exact ⟨notMem_erase _ _, by rwa [insert_erase hv]⟩
  · rintro ⟨hv, h⟩
    exact ⟨_, ⟨h, mem_insert_self _ _⟩, erase_insert hv⟩

omit [Fintype V] in
theorem matching_sides {G : SimpleGraph V} {v : V} {T : Finset (Finset V)} (h : System G T) :
    Matching G v (sides v T) := by
  constructor
  · intro e he
    obtain ⟨hv, ht⟩ := mem_sides.1 he
    have hc := h.1 _ ht
    refine ⟨⟨hc.isClique.subset (by simp), ?_⟩, fun x hx => ?_⟩
    · have := hc.card_eq
      rw [card_insert_of_notMem hv] at this
      omega
    · exact hc.isClique (by simp) (by simp [hx]) (by rintro rfl; exact hv hx)
  · intro e he f hf x hxe hxf
    obtain ⟨hv, ht⟩ := mem_sides.1 he
    obtain ⟨hv', ht'⟩ := mem_sides.1 hf
    have := h.2 _ ht _ ht' v x (by rintro rfl; exact hv hxe) (by simp) (by simp [hxe]) (by simp)
      (by simp [hxf])
    rw [← erase_insert hv, this, erase_insert hv']

omit [Fintype V] in
theorem system_rest {G : SimpleGraph V} {v : V} {T : Finset (Finset V)} (h : System G T) :
    System (rest G v (sides v T)) (T.filter fun t => v ∉ t) := by
  constructor
  · intro t ht
    obtain ⟨ht, hv⟩ := mem_filter.1 ht
    refine ⟨fun x hx y hy hxy => ⟨(h.1 t ht).isClique hx hy hxy, ?_, ?_, ?_⟩, (h.1 t ht).card_eq⟩
    · rintro rfl; exact hv hx
    · rintro rfl; exact hv hy
    · rintro e he ⟨hxe, hye⟩
      have := h.2 _ ht _ (mem_sides.1 he).2 x y hxy hx hy (by simp [hxe]) (by simp [hye])
      exact hv (this ▸ mem_insert_self _ _)
  · intro a ha b hb
    exact h.2 a (mem_filter.1 ha).1 b (mem_filter.1 hb).1

omit [Fintype V] [DecidableEq V] in
theorem notMem_of_rest {G : SimpleGraph V} {v : V} {M : Finset (Finset V)} {t : Finset V}
    (h : (rest G v M).IsNClique 3 t) : v ∉ t := by
  intro hv
  obtain ⟨y, hy, hne⟩ := exists_mem_ne (by rw [h.card_eq]; norm_num : 1 < t.card) v
  exact (h.isClique hv hy hne.symm).2.1 rfl

omit [Fintype V] in
theorem system_glue {G : SimpleGraph V} {v : V} {M T : Finset (Finset V)} (hM : Matching G v M)
    (hT : System (rest G v M) T) : System G (T ∪ M.image fun e => insert v e) := by
  have hvM : ∀ e ∈ M, v ∉ e := fun e he hv => (hM.1 e he).2 v hv |>.ne rfl
  have mix : ∀ t ∈ T, ∀ e ∈ M, ∀ x y, x ≠ y → x ∈ t → y ∈ t → x ∈ insert v e → y ∈ insert v e →
      False := by
    intro t ht e he x y hxy hx hy hx' hy'
    have hv := notMem_of_rest (hT.1 t ht)
    have hxv : x ≠ v := by rintro rfl; exact hv hx
    have hyv : y ≠ v := by rintro rfl; exact hv hy
    exact ((hT.1 t ht).isClique hx hy hxy).2.2.2 e he
      ⟨(mem_insert.1 hx').resolve_left hxv, (mem_insert.1 hy').resolve_left hyv⟩
  constructor
  · intro t ht
    rcases mem_union.1 ht with ht | ht
    · exact ⟨fun x hx y hy hxy => ((hT.1 t ht).isClique hx hy hxy).1, (hT.1 t ht).card_eq⟩
    · obtain ⟨e, he, rfl⟩ := mem_image.1 ht
      exact (hM.1 e he).1.insert (hM.1 e he).2
  · intro a ha b hb x y hxy hxa hya hxb hyb
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact hT.2 a ha b hb x y hxy hxa hya hxb hyb
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hb
      exact (mix a ha e he x y hxy hxa hya hxb hyb).elim
    · obtain ⟨e, he, rfl⟩ := mem_image.1 ha
      exact (mix b hb e he x y hxy hxb hyb hxa hya).elim
    · obtain ⟨e, he, rfl⟩ := mem_image.1 ha
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hb
      by_cases hxv : x = v
      · subst hxv
        rw [hM.2 e he f hf y ((mem_insert.1 hya).resolve_left hxy.symm)
          ((mem_insert.1 hyb).resolve_left hxy.symm)]
      · rw [hM.2 e he f hf x ((mem_insert.1 hxa).resolve_left hxv)
          ((mem_insert.1 hxb).resolve_left hxv)]

open Classical in
/-- `s(G) = ∑ s((G - v) - M)`, over the matchings `M` among the neighbours of `v`. -/
theorem removal (G : SimpleGraph V) (v : V) :
    s G = ∑ M ∈ univ.filter (fun M => Matching G v M), s (rest G v M) := by
  rw [s, card_eq_sum_card_fiberwise (f := sides v)
    (t := univ.filter fun M => Matching G v M)
    (fun T hT => by simpa using matching_sides (by simpa using hT))]
  refine sum_congr rfl fun M hM => ?_
  replace hM : Matching G v M := by simpa using hM
  have hvM : ∀ e ∈ M, v ∉ e := fun e he hv => (hM.1 e he).2 v hv |>.ne rfl
  refine card_bij' (fun T _ => T.filter fun t => v ∉ t)
    (fun T _ => T ∪ M.image fun e => insert v e) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT ⊢
    exact hT.2 ▸ system_rest hT.1
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT ⊢
    refine ⟨system_glue hM hT, ?_⟩
    ext e
    rw [mem_sides]
    constructor
    · rintro ⟨hv, h⟩
      rcases mem_union.1 h with h | h
      · exact (notMem_of_rest (hT.1 _ h) (mem_insert_self _ _)).elim
      · obtain ⟨f, hf, h⟩ := mem_image.1 h
        rwa [← erase_insert hv, ← h, erase_insert (hvM f hf)]
    · exact fun he => ⟨hvM e he, mem_union_right _ (mem_image_of_mem _ he)⟩
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    ext t
    simp only [mem_union, mem_filter, mem_image]
    constructor
    · rintro (h | ⟨e, he, rfl⟩)
      · exact h.1
      · rw [← hT.2] at he; exact (mem_sides.1 he).2
    · intro h
      by_cases hv : v ∈ t
      · refine Or.inr ⟨t.erase v, ?_, insert_erase hv⟩
        rw [← hT.2, mem_sides]
        exact ⟨notMem_erase _ _, by rwa [insert_erase hv]⟩
      · exact Or.inl ⟨h, hv⟩
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    ext t
    simp only [mem_union, mem_filter, mem_image]
    constructor
    · rintro ⟨h | ⟨e, he, rfl⟩, hv⟩
      · exact h
      · exact (hv (mem_insert_self _ _)).elim
    · exact fun h => ⟨Or.inl h, notMem_of_rest (hT.1 t h)⟩

end PartialTripleSystems
