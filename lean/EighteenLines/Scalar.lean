import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

namespace EighteenLines
set_option maxHeartbeats 1500000

noncomputable def cap : ℝ := 2500/7499
def term (x : ℝ) := 3*x^2 - x
noncomputable def gap (s t : ℝ) := (s - 27/5)^2 - 6*t

theorem step (s t x : ℝ) (hx : 0 ≤ x) (hc : x ≤ cap)
    (ha : 0 < gap s t) (hb : 0 < gap (s+cap) (t+term cap)) :
    0 < gap (s+x) (t+term x) := by
  have he : cap * gap (s+x) (t+term x) =
      (cap-x)*gap s t + x*gap (s+cap) (t+term cap) + 17*cap*x*(cap-x) := by
    unfold gap term
    ring
  have pos : 0 < cap := by norm_num [cap]
  rcases hx.eq_or_lt with h|h
  · simpa [← h,term] using ha
  have h1 := mul_nonneg (sub_nonneg.mpr hc) ha.le
  have h2 := mul_pos h hb
  have h3 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 17) pos.le) hx) (sub_nonneg.mpr hc)
  apply pos_of_mul_pos_right _ pos.le
  rw [he]
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h1 h2) h3

theorem corners (k : ℕ) (hk : k ≤ 18) :
    0 < gap (k*cap) (k*term cap) := by
  interval_cases k <;> norm_num [gap,term,cap]

theorem bound (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ cap)
    (k : ℕ) (hk : k + xs.length ≤ 18) :
    0 < gap (k*cap + xs.sum) (k*term cap + (xs.map term).sum) := by
  induction xs generalizing k with
  | nil => simpa using corners k (by simpa using hk)
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ cap := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons] at hk
    have a := ih ht k (by omega)
    have b := ih ht (k+1) (by omega)
    push_cast at b
    have xh := h x (by simp)
    have c := step _ _ x xh.1 xh.2 a (by
      convert b using 2 <;> ring)
    simp only [List.map_cons, List.sum_cons]
    convert c using 2 <;> ring

theorem plane_obstruction (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ cap)
    (hl : xs.length = 18) :
    6 * (xs.map term).sum < (xs.sum - 27/5)^2 := by
  have b := bound xs h 0 (by omega)
  simpa [gap,sub_pos] using b

end EighteenLines
