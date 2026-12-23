import RightTriangles.Step

/-! # The triangles with a leg parallel to an axis -/

open Finset

namespace RightTriangles

/-- Those with a leg parallel to an axis. -/
def axis (k : ℕ) (e : ℤ) : Finset Triple :=
  {t ∈ full k e | t.2.1.1 = t.1.1 ∨ t.2.2.1 = t.1.1}

/-- The right triangle with right angle at height `y` on one vertical side (the left one if `s`),
a vertical leg to height `z` and a horizontal leg to the other side. -/
def corner (e : ℤ) (p : Bool × ℤ × ℤ) : Triple :=
  if p.1 = true then
    if p.2.1 < p.2.2 then ((0, p.2.1), (e, p.2.1), (0, p.2.2)) else ((0, p.2.1), (0, p.2.2), (e, p.2.1))
  else
    if p.2.1 < p.2.2 then ((e, p.2.1), (e, p.2.2), (0, p.2.1)) else ((e, p.2.1), (0, p.2.1), (e, p.2.2))

theorem card_axis (k : ℕ) {e : ℤ} (he : 0 < e) : #(axis k e) = 2 * (k * (k + 1)) := by
  have hc : #((univ : Finset Bool) ×ˢ (Icc 0 (k : ℤ)).offDiag) = 2 * (k * (k + 1)) := by
    rw [card_product, offDiag_card, Int.card_Icc]
    have : ((k : ℤ) + 1 - 0).toNat = k + 1 := by omega
    rw [this, show (k + 1) * (k + 1) - (k + 1) = k * (k + 1) by
      rw [Nat.sub_eq_iff_eq_add (Nat.le_mul_self _)]; ring]
    simp
  rw [← hc]
  symm
  refine card_bij (fun p _ => corner e p) ?_ ?_ ?_
  · rintro ⟨s, y, z⟩ hp
    simp only [mem_product, mem_univ, true_and, mem_offDiag, mem_Icc] at hp
    obtain ⟨⟨y0, y1⟩, ⟨z0, z1⟩, hne⟩ := hp
    simp only [axis, full, mem_filter, mem_tri, Good, corner]
    rcases lt_or_gt_of_ne hne with hl | hl
    · have hm := mul_pos he (sub_pos.2 hl)
      cases s <;> simp only [hl, if_true, Bool.false_eq_true, if_false] <;>
        refine ⟨⟨⟨by omega, by ring, by nlinarith⟩, by simp, by simp⟩, by simp⟩
    · have hm := mul_pos he (sub_pos.2 hl)
      cases s <;> simp only [not_lt.2 hl.le, if_true, Bool.false_eq_true, if_false] <;>
        refine ⟨⟨⟨by omega, by ring, by nlinarith⟩, by simp, by simp⟩, by simp⟩
  · rintro ⟨s, y, z⟩ hp ⟨s', y', z'⟩ hp' h
    simp only [corner] at h
    cases s <;> cases s' <;> simp only [if_true, Bool.false_eq_true, if_false] at h <;>
      split_ifs at h <;> simp only [Prod.mk.injEq] at h ⊢ <;> simp <;> omega
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩, ⟨c, d⟩⟩ ht
    simp only [axis, full, mem_filter, mem_tri, Good] at ht
    obtain ⟨⟨⟨hb, h1, h2⟩, h0, he'⟩, hx⟩ := ht
    rcases hx with rfl | rfl
    · have hbq : b ≠ q := by rintro rfl; simp at h2
      have hdq : d = q := by
        have : (b - q) * (d - q) = 0 := by linear_combination h1
        rcases mul_eq_zero.1 this with u | u
        · exact absurd (by linarith) hbq
        · linarith
      subst hdq
      have h3 : 0 < (d - b) * (c - a) := by linarith
      rcases lt_or_gt_of_ne hbq with hl | hl
      · have hac : a < c := by nlinarith
        obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = e := by omega
        refine ⟨(true, d, b), ?_, ?_⟩
        · simp only [mem_product, mem_univ, true_and, mem_offDiag, mem_Icc]; omega
        · simp [corner, not_lt.2 hl.le]
      · have hac : c < a := by nlinarith
        obtain ⟨rfl, rfl⟩ : c = 0 ∧ a = e := by omega
        refine ⟨(false, d, b), ?_, ?_⟩
        · simp only [mem_product, mem_univ, true_and, mem_offDiag, mem_Icc]; omega
        · simp [corner, hl]
    · have hbq : d ≠ q := by rintro rfl; simp at h2
      have hdq : b = q := by
        have : (b - q) * (d - q) = 0 := by linear_combination h1
        rcases mul_eq_zero.1 this with u | u
        · linarith
        · exact absurd (by linarith) hbq
      subst hdq
      have h3 : 0 < (a - c) * (d - b) := by linarith
      rcases lt_or_gt_of_ne hbq with hl | hl
      · have hac : a < c := by nlinarith
        obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = e := by omega
        refine ⟨(false, b, d), ?_, ?_⟩
        · simp only [mem_product, mem_univ, true_and, mem_offDiag, mem_Icc]; omega
        · simp [corner, not_lt.2 hl.le]
      · have hac : c < a := by nlinarith
        obtain ⟨rfl, rfl⟩ : c = 0 ∧ a = e := by omega
        refine ⟨(true, b, d), ?_, ?_⟩
        · simp only [mem_product, mem_univ, true_and, mem_offDiag, mem_Icc]; omega
        · simp [corner, hl]

end RightTriangles
