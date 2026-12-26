import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Real.Star
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Points of the plane, orientations and convex pentagons.
-/
open Finset
namespace ConvexPentagons

/-- Twice the signed area of the triangle `a b c`. -/
def area (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- No three points of the set lie on a line. -/
def GeneralPosition (S : Finset (ℝ × ℝ)) : Prop :=
  ∀ T ⊆ S, T.card = 3 → ¬ Collinear ℝ (T : Set (ℝ × ℝ))

open Classical in
/-- The number of subsets of five points in convex position. -/
noncomputable def pentagons (S : Finset (ℝ × ℝ)) : ℕ :=
  ((S.powersetCard 5).filter fun T : Finset (ℝ × ℝ) => ConvexIndependent ℝ (Subtype.val : ↥(T : Set (ℝ × ℝ)) → ℝ × ℝ)).card

theorem collinear_of_area {a b c : ℝ × ℝ} (h : area a b c = 0) : Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  by_cases hab : a = b
  · subst hab; simpa using collinear_pair ℝ a c
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  refine ⟨b - a, ?_⟩
  have hn : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≠ 0 := by
    intro h0
    have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    exact hab (Prod.ext (by linarith) (by linarith))
  unfold area at h
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2)) / ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2), ?_⟩
    ext
    · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      field_simp
      linear_combination (-(b.2 - a.2)) * h
    · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp
      linear_combination (b.1 - a.1) * h

theorem area_ne_zero {S : Finset (ℝ × ℝ)} (hS : GeneralPosition S) {a b c : ℝ × ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : area a b c ≠ 0 := by
  intro h
  refine hS {a, b, c} ?_ ?_ ?_
  · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]), card_singleton]
  · simpa using collinear_of_area h

/-- What the search uses about the orientations of points: `s a b c` says that `a b c` turns left. -/
structure Orient {ι : Type*} (s : ι → ι → ι → Bool) : Prop where
  rot : ∀ a b c, s b c a = s a b c
  swap : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → s b a c = !s a b c
  inside : ∀ a b x p, s a b p = true → s b x p = true → s x a p = true → s a b x = true
  trans : ∀ t p q r u, s t q p = true → s t q r = true → s t q u = true → s t p r = true → s t r u = true → s t p u = true
  gap : ∀ (a p : ι) (X : Finset ι), X.Nonempty → a ∉ X → p ∉ X → a ≠ p →
    ∃ f ∈ X, ∀ x ∈ X, x ≠ f → (s a x f = true ↔ s a x p = s a f p)

open Classical in
/-- The orientations of a labelled set of points. -/
noncomputable def signs {ι : Type*} (p : ι → ℝ × ℝ) (a b c : ι) : Bool := decide (0 < area (p a) (p b) (p c))

theorem orient_signs {ι : Type*} (p : ι → ℝ × ℝ)
    (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → area (p a) (p b) (p c) ≠ 0) : Orient (signs p) where
  rot a b c := by
    have : area (p b) (p c) (p a) = area (p a) (p b) (p c) := by unfold area; ring
    simp [signs, this]
  swap a b c h1 h2 h3 := by
    have e : area (p b) (p a) (p c) = - area (p a) (p b) (p c) := by unfold area; ring
    have := h a b c h1 h2 h3
    simp only [signs, e]
    rcases lt_or_gt_of_ne this with g | g
    · simp [g, g.le]
    · simp [g, g.le]
  inside a b x q h1 h2 h3 := by
    simp only [signs, decide_eq_true_eq] at *
    have : area (p a) (p b) (p x) = area (p a) (p b) (p q) + area (p b) (p x) (p q) + area (p x) (p a) (p q) := by
      unfold area; ring
    linarith
  trans t a b c d h1 h2 h3 h4 h5 := by
    simp only [signs, decide_eq_true_eq] at *
    have e : area (p t) (p a) (p d) * area (p t) (p b) (p c) =
        area (p t) (p a) (p c) * area (p t) (p b) (p d) + area (p t) (p b) (p a) * area (p t) (p c) (p d) := by
      unfold area; ring
    have : 0 < area (p t) (p a) (p d) * area (p t) (p b) (p c) := by
      rw [e]; exact add_pos (mul_pos h4 h3) (mul_pos h1 h5)
    exact pos_of_mul_pos_left this h2.le
  gap a q X hX ha hq haq := by
    set c : ι → ℝ := fun x => area (p a) (p x) (p q) with hc
    set d : ι → ℝ := fun x => ((p x).1 - (p a).1) * ((p q).1 - (p a).1) + ((p x).2 - (p a).2) * ((p q).2 - (p a).2) with hd
    obtain ⟨f, hf, hm⟩ := X.exists_max_image (fun x => d x / c x) hX
    refine ⟨f, hf, fun x hx hxf => ?_⟩
    have hax : a ≠ x := fun e => ha (e ▸ hx)
    have haf : a ≠ f := fun e => ha (e ▸ hf)
    have hqx : x ≠ q := fun e => hq (e ▸ hx)
    have hqf : f ≠ q := fun e => hq (e ▸ hf)
    have cx : c x ≠ 0 := h a x q hax haq hqx
    have cf : c f ≠ 0 := h a f q haf haq hqf
    have e0 : area (p a) (p x) (p f) ≠ 0 := h a x f hax haf hxf
    have key : area (p a) (p x) (p f) * (((p q).1 - (p a).1) ^ 2 + ((p q).2 - (p a).2) ^ 2) = c x * d f - d x * c f := by
      simp only [hc, hd]; unfold area; ring
    have hN : 0 < ((p q).1 - (p a).1) ^ 2 + ((p q).2 - (p a).2) ^ 2 := by
      rcases eq_or_lt_of_le (add_nonneg (sq_nonneg ((p q).1 - (p a).1)) (sq_nonneg ((p q).2 - (p a).2))) with g | g
      · exfalso; apply cx
        have h1 : (p q).1 - (p a).1 = 0 := by nlinarith [sq_nonneg ((p q).1 - (p a).1), sq_nonneg ((p q).2 - (p a).2)]
        have h2 : (p q).2 - (p a).2 = 0 := by nlinarith [sq_nonneg ((p q).1 - (p a).1), sq_nonneg ((p q).2 - (p a).2)]
        simp only [hc]; unfold area; rw [h1, h2]; ring
      · exact g
    have hle : d x / c x ≤ d f / c f := hm x hx
    have hdiv : c x * d f - d x * c f = (d f / c f - d x / c x) * (c x * c f) := by field_simp
    have hpos : 0 < d f / c f - d x / c x := by
      rcases eq_or_lt_of_le hle with g | g
      · exfalso; rw [hdiv, g, sub_self, zero_mul] at key
        exact e0 ((mul_eq_zero.mp key).resolve_right hN.ne')
      · linarith
    have main : 0 < area (p a) (p x) (p f) ↔ 0 < c x * c f := by
      rw [← mul_pos_iff_of_pos_right hN, key, hdiv, mul_pos_iff_of_pos_left hpos]
    simp only [signs, decide_eq_true_eq]
    change 0 < area (p a) (p x) (p f) ↔ decide (0 < c x) = decide (0 < c f)
    rw [main]
    rcases lt_or_gt_of_ne cx with g1 | g1 <;> rcases lt_or_gt_of_ne cf with g2 | g2
    · simp [mul_pos_of_neg_of_neg g1 g2, g1.le, g2.le, not_lt.mpr]
    · simp [(mul_neg_of_neg_of_pos g1 g2).le, not_lt.mpr, g1.le, g2]
    · simp [(mul_neg_of_pos_of_neg g1 g2).le, not_lt.mpr, g2.le, g1]
    · simp [mul_pos g1 g2, g1, g2]

/-- Five labels, in this cyclic order, are the corners of a convex pentagon. -/
def Corner {ι : Type*} (s : ι → ι → ι → Bool) (a b c d e : ι) : Prop :=
  s a b c = true ∧ s a b d = true ∧ s a b e = true ∧ s a c d = true ∧ s a c e = true ∧ s a d e = true ∧
  s b c d = true ∧ s b c e = true ∧ s b d e = true ∧ s c d e = true

theorem Corner.next {ι : Type*} {s : ι → ι → ι → Bool} (h : ∀ a b c, s b c a = s a b c) {a b c d e : ι}
    (H : Corner s a b c d e) : Corner s b c d e a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h0⟩ := H
  refine ⟨h7, h8, ?_, h9, ?_, ?_, h0, ?_, ?_, ?_⟩ <;> rw [h] <;> assumption

/-- A corner of a convex pentagon is outside the hull of any set of points beyond the line of its two neighbours. -/
theorem notMem_hull {a b e : ℝ × ℝ} {T : Set (ℝ × ℝ)} (h0 : 0 < area a b e) (hT : ∀ z ∈ T, 0 ≤ area b z e) :
    a ∉ convexHull ℝ T := by
  have hc : Convex ℝ {z : ℝ × ℝ | 0 ≤ area b z e} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq, area, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    have : (u * x.1 + v * y.1 - b.1) * (e.2 - b.2) - (u * x.2 + v * y.2 - b.2) * (e.1 - b.1)
        = u * ((x.1 - b.1) * (e.2 - b.2) - (x.2 - b.2) * (e.1 - b.1)) + v * ((y.1 - b.1) * (e.2 - b.2) - (y.2 - b.2) * (e.1 - b.1)) := by
      have : v = 1 - u := by linarith
      subst this; ring
    rw [this]; positivity
  intro h
  have hs : T ⊆ {z : ℝ × ℝ | 0 ≤ area b z e} := fun z hz => hT z hz
  have : 0 ≤ area b a e := convexHull_min hs hc h
  have e1 : area b a e = - area a b e := by unfold area; ring
  linarith

theorem convexIndependent_of_corner {ι : Type*} {p : ι → ℝ × ℝ} {a b c d e : ι} (H : Corner (signs p) a b c d e) :
    ConvexIndependent ℝ ((↑) : ({p a, p b, p c, p d, p e} : Set (ℝ × ℝ)) → ℝ × ℝ) := by
  have rot : ∀ a b c, signs p b c a = signs p a b c := by
    intro a b c
    have : area (p b) (p c) (p a) = area (p a) (p b) (p c) := by unfold area; ring
    simp [signs, this]
  have one : ∀ a b c d e, Corner (signs p) a b c d e → p a ∉ convexHull ℝ {p b, p c, p d, p e} := by
    intro a b c d e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h0⟩
    simp only [signs, decide_eq_true_eq] at *
    refine notMem_hull (b := p b) (e := p e) h3 ?_
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · simp [area]
    · exact h8.le
    · exact h9.le
    · unfold area; ring_nf; rfl
  have H1 := H.next rot; have H2 := H1.next rot; have H3 := H2.next rot; have H4 := H3.next rot
  rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
  intro z hz hm
  have sub : ∀ {u : ℝ × ℝ} {T : Set (ℝ × ℝ)}, ({p a, p b, p c, p d, p e} : Set (ℝ × ℝ)) ⊆ insert u T → 
      u ∈ convexHull ℝ (({p a, p b, p c, p d, p e} : Set (ℝ × ℝ)) \ {u}) → u ∈ convexHull ℝ T := by
    intro u T h h'
    refine convexHull_mono ?_ h'
    rintro x ⟨hx, hu⟩
    exact (h hx).resolve_left hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact one _ _ _ _ _ H (sub (by intro x; simp) hm)
  · exact one _ _ _ _ _ H1 (sub (by intro x; simp; tauto) hm)
  · exact one _ _ _ _ _ H2 (sub (by intro x; simp; tauto) hm)
  · exact one _ _ _ _ _ H3 (sub (by intro x; simp; tauto) hm)
  · exact one _ _ _ _ _ H4 (sub (by intro x; simp; tauto) hm)

end ConvexPentagons
