import RightTriangles.Step

/-!
# The triangles that touch both vertical sides of a long box

If the box has length `e ≥ k² + 1`, those with a leg parallel to an axis are `2k(k+1)`. There are
no others, except four when `e = k² + 1`.
-/

open Finset

namespace RightTriangles

/-- The legs `(a, b)` and `(c, d)`, perpendicular and not parallel to the axes, with heights at
most `k`: if the ends of the legs and the right angle span a length `e ≥ k² + 1`, everything is
determined. -/
theorem oblique {k a b c d : ℤ} (h : a * c + b * d = 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (hb : -k ≤ b ∧ b ≤ k) (hd : -k ≤ d ∧ d ≤ k)
    (hs : k * k + 1 ≤ a ∨ k * k + 1 ≤ -a ∨ k * k + 1 ≤ c ∨ k * k + 1 ≤ -c ∨
      k * k + 1 ≤ a - c ∨ k * k + 1 ≤ c - a) :
    ((a = 1 ∧ c = -(k * k)) ∨ (a = -1 ∧ c = k * k) ∨ (a = k * k ∧ c = -1) ∨
      (a = -(k * k) ∧ c = 1)) ∧ ((b = k ∧ d = k) ∨ (b = -k ∧ d = -k)) := by
  have hbd1 : b * d ≤ k * k := by
    nlinarith [mul_nonneg (sub_nonneg.2 hb.1) (sub_nonneg.2 hd.2),
      mul_nonneg (sub_nonneg.2 hb.2) (sub_nonneg.2 hd.1)]
  have hbd2 : -(k * k) ≤ b * d := by
    nlinarith [mul_nonneg (sub_nonneg.2 hb.1) (sub_nonneg.2 hd.1),
      mul_nonneg (sub_nonneg.2 hb.2) (sub_nonneg.2 hd.2)]
  have hy : b * d = k * k → (b = k ∧ d = k) ∨ (b = -k ∧ d = -k) := by
    intro e
    have e1 : (k - b) * (k + d) + (k + b) * (k - d) = 0 := by linear_combination -2 * e
    have p1 := mul_nonneg (sub_nonneg.2 hb.2) (show 0 ≤ k + d by linarith)
    have p2 := mul_nonneg (show 0 ≤ k + b by linarith) (sub_nonneg.2 hd.2)
    rcases mul_eq_zero.1 (show (k - b) * (k + d) = 0 by linarith) with u | u <;>
      rcases mul_eq_zero.1 (show (k + b) * (k - d) = 0 by linarith) with v | v
    · left; constructor <;> nlinarith
    · left; constructor <;> linarith
    · right; constructor <;> linarith
    · right; constructor <;> nlinarith
  rcases lt_or_gt_of_ne ha with a1 | a1 <;> rcases lt_or_gt_of_ne hc with c1 | c1
  · exfalso
    have h1 := mul_nonneg (show 0 ≤ -a by linarith) (show 0 ≤ -c - 1 by linarith)
    have h2 := mul_nonneg (show 0 ≤ -c by linarith) (show 0 ≤ -a - 1 by linarith)
    rcases hs with s | s | s | s | s | s <;> nlinarith
  · have h1 := mul_nonneg (show 0 ≤ -a - 1 by linarith) (show 0 ≤ c - 1 by linarith)
    have s : k * k + 1 ≤ c - a := by rcases hs with s | s | s | s | s | s <;> linarith
    refine ⟨?_, hy (by nlinarith)⟩
    rcases mul_eq_zero.1 (show (-a - 1) * (c - 1) = 0 by nlinarith) with u | u
    · right; left; have : a = -1 := by linarith
      subst this; constructor <;> linarith
    · right; right; right; have : c = 1 := by linarith
      subst this; constructor <;> linarith
  · have h1 := mul_nonneg (show 0 ≤ a - 1 by linarith) (show 0 ≤ -c - 1 by linarith)
    have s : k * k + 1 ≤ a - c := by rcases hs with s | s | s | s | s | s <;> linarith
    refine ⟨?_, hy (by nlinarith)⟩
    rcases mul_eq_zero.1 (show (a - 1) * (-c - 1) = 0 by nlinarith) with u | u
    · left; have : a = 1 := by linarith
      subst this; constructor <;> linarith
    · right; right; left; have : c = -1 := by linarith
      subst this; constructor <;> linarith
  · exfalso
    have h1 := mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ c - 1 by linarith)
    have h2 := mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ a - 1 by linarith)
    rcases hs with s | s | s | s | s | s <;> nlinarith

end RightTriangles
