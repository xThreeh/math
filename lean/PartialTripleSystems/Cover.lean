import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Powerset

/-! # Partial triple systems by the points that they cover -/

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

/-- The system carried to another set of points. -/
def push {V W : Type*} (f : V ↪ W) (T : Finset (Finset V)) : Finset (Finset W) :=
  T.map ⟨Finset.map f, Finset.map_injective f⟩

theorem push_injective {V W : Type*} (f : V ↪ W) : Function.Injective (push f) :=
  Finset.map_injective _

theorem mem_push {V W : Type*} (f : V ↪ W) (T : Finset (Finset V)) (t : Finset W) :
    t ∈ push f T ↔ ∃ s ∈ T, s.map f = t := by
  simp [push]

theorem partial_push {V W : Type*} (f : V ↪ W) (T : Finset (Finset V)) :
    Partial (push f T) ↔ Partial T := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => by rw [← card_map f]; exact h1 _ ((mem_push _ _ _).2 ⟨t, ht, rfl⟩), ?_⟩
    intro s hs t ht x y hxy h3 h4 h5 h6
    exact Finset.map_injective f (h2 _ ((mem_push _ _ _).2 ⟨s, hs, rfl⟩) _
      ((mem_push _ _ _).2 ⟨t, ht, rfl⟩) (f x) (f y) (f.injective.ne hxy) (mem_map_of_mem _ h3)
      (mem_map_of_mem _ h4) (mem_map_of_mem _ h5) (mem_map_of_mem _ h6))
  · rintro ⟨h1, h2⟩
    constructor
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := (mem_push _ _ _).1 ht
      rw [card_map]; exact h1 s hs
    · intro s hs t ht x y hxy h3 h4 h5 h6
      obtain ⟨s, hs', rfl⟩ := (mem_push _ _ _).1 hs
      obtain ⟨t, ht', rfl⟩ := (mem_push _ _ _).1 ht
      obtain ⟨x, hx, rfl⟩ := mem_map.1 h3
      obtain ⟨y, hy, rfl⟩ := mem_map.1 h4
      rw [h2 s hs' t ht' x y (fun h => hxy (h ▸ rfl)) hx hy ((mem_map' f).1 h5) ((mem_map' f).1 h6)]

theorem a_congr {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) : a V = a W := by
  classical
  refine card_bij (fun T _ => push e.toEmbedding T) ?_ (fun _ _ _ _ h => push_injective _ h) ?_
  · intro T hT
    simp only [mem_filter, mem_univ, true_and, partial_push] at hT ⊢
    refine ⟨hT.1, fun v => ?_⟩
    obtain ⟨t, ht, hv⟩ := hT.2 (e.symm v)
    exact ⟨_, (mem_push _ _ _).2 ⟨t, ht, rfl⟩, mem_map.2 ⟨_, hv, by simp⟩⟩
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    have h : push e.toEmbedding (push e.symm.toEmbedding T) = T := by
      ext t
      simp only [mem_push]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        simpa [map_map] using hs
      · intro ht
        exact ⟨_, ⟨t, ht, rfl⟩, by simp [map_map]⟩
    refine ⟨push e.symm.toEmbedding T, ?_, h⟩
    simp only [mem_filter, mem_univ, true_and, partial_push]
    refine ⟨hT.1, fun v => ?_⟩
    obtain ⟨t, ht, hv⟩ := hT.2 (e v)
    exact ⟨_, (mem_push _ _ _).2 ⟨t, ht, rfl⟩, mem_map.2 ⟨_, hv, by simp⟩⟩

open Classical in
/-- The systems that cover exactly the points of `S`. -/
theorem card_support {V : Type*} [Fintype V] (S : Finset V) :
    (univ.filter fun T : Finset (Finset V) => Partial T ∧ ∀ v, v ∈ S ↔ ∃ t ∈ T, v ∈ t).card = a S := by
  symm
  refine card_bij (fun T _ => push (Function.Embedding.subtype _) T) ?_
    (fun _ _ _ _ h => push_injective _ h) ?_
  · intro T hT
    simp only [mem_filter, mem_univ, true_and, partial_push] at hT ⊢
    refine ⟨hT.1, fun v => ⟨fun hv => ?_, ?_⟩⟩
    · obtain ⟨t, ht, h⟩ := hT.2 ⟨v, hv⟩
      exact ⟨_, (mem_push _ _ _).2 ⟨t, ht, rfl⟩, mem_map.2 ⟨_, h, rfl⟩⟩
    · rintro ⟨t, ht, h⟩
      obtain ⟨s, _, rfl⟩ := (mem_push _ _ _).1 ht
      obtain ⟨x, _, rfl⟩ := mem_map.1 h
      exact x.2
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    have key : ∀ t ∈ T, (t.subtype (· ∈ S)).map (Function.Embedding.subtype _) = t := by
      intro t ht
      rw [subtype_map]
      exact filter_true_of_mem fun x hx => (hT.2 x).2 ⟨t, ht, hx⟩
    have h : push (Function.Embedding.subtype _) (T.image fun t => t.subtype (· ∈ S)) = T := by
      ext t
      simp only [mem_push, mem_image]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        rwa [key s hs]
      · intro ht
        exact ⟨_, ⟨t, ht, rfl⟩, key t ht⟩
    refine ⟨T.image fun t => t.subtype (· ∈ S), ?_, h⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨(partial_push (Function.Embedding.subtype (· ∈ S)) _).1 (by rw [h]; exact hT.1), fun v => ?_⟩
    obtain ⟨t, ht, hv⟩ := (hT.2 v).1 v.2
    exact ⟨_, mem_image_of_mem _ ht, by simpa using hv⟩

/-- `b(n) = ∑ C(n, k) a(k)`, with `n` the number of points. -/
theorem binomial (V : Type*) [Fintype V] :
    b V = ∑ k ∈ range (Fintype.card V + 1), (Fintype.card V).choose k * a (Fin k) := by
  classical
  have h := card_eq_sum_card_fiberwise (s := univ.filter fun T : Finset (Finset V) => Partial T)
    (t := (univ : Finset V).powerset) (f := fun T => univ.filter fun v => ∃ t ∈ T, v ∈ t)
    (fun G _ => by simp)
  have h' : ∀ S ∈ (univ : Finset V).powerset,
      ((univ.filter fun T : Finset (Finset V) => Partial T).filter
        fun T => (univ.filter fun v => ∃ t ∈ T, v ∈ t) = S).card = a (Fin S.card) := by
    intro S _
    rw [← a_congr S.equivFin, ← card_support, filter_filter]
    refine congrArg card ?_
    ext G
    simp only [mem_filter, mem_univ, true_and, Finset.ext_iff]
    exact and_congr_right fun _ => forall_congr' fun v => Iff.comm
  rw [sum_congr rfl h', sum_powerset_apply_card (fun k => a (Fin k))] at h
  rw [b]
  convert h using 1
  simp [Finset.card_univ]

end PartialTripleSystems
