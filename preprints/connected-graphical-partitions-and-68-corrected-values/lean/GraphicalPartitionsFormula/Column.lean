import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Sums over one column of the recurrence

For a fixed `k`, with `x = α k` and `y = exp (-x)`, the sums `∑ m ^ j y ^ m` that the recurrence needs, and their bounds
by powers of `x`.
-/

open Finset Real

namespace GraphicalPartitionsFormula

theorem exp_neg_lt_one {u : ℝ} (hu : 0 < u) : exp (-u) < 1 := by
  rw [← exp_zero]
  exact exp_lt_exp.2 (by linarith)

theorem hasSum_choose (j : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    HasSum (fun n : ℕ => ((n + j).choose j : ℝ) * y ^ n) (1 / (1 - y) ^ (j + 1)) :=
  hasSum_choose_mul_geometric_of_norm_lt_one j (by rwa [norm_eq_abs, abs_of_nonneg h0])

theorem choose_two (n : ℕ) : (((n + 2).choose 2 : ℕ) : ℝ) = (n + 1) * (n + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, Nat.choose_succ_succ' (n + 2) 1, Nat.cast_add, ih,
      Nat.choose_one_right]
    push_cast; ring

theorem choose_three (n : ℕ) :
    (((n + 3).choose 3 : ℕ) : ℝ) = (n + 1) * (n + 2) * (n + 3) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by ring, Nat.choose_succ_succ' (n + 3) 2, Nat.cast_add, ih,
      show n + 3 = (n + 1) + 2 by ring, choose_two]
    push_cast; ring

theorem choose_four (n : ℕ) :
    (((n + 4).choose 4 : ℕ) : ℝ) = (n + 1) * (n + 2) * (n + 3) * (n + 4) / 24 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 4 = (n + 4) + 1 by ring, Nat.choose_succ_succ' (n + 4) 3, Nat.cast_add, ih,
      show n + 4 = (n + 1) + 3 by ring, choose_three]
    push_cast; ring

/-- `y / (1 - y)²` is `1 / (4 sinh² (x / 2))`. -/
theorem sq_eq (x : ℝ) : (1 - exp (-x)) ^ 2 = exp (-x) * (2 * cosh x - 2) := by
  have h : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [cosh_eq]
  linear_combination -h

theorem cosh_upper {x : ℝ} (hx : x ^ 2 < 12) : (2 * cosh x - 2) * (1 - x ^ 2 / 12) ≤ x ^ 2 := by
  have h1 : HasSum (fun n : ℕ => x ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) (cosh x - 1) := by
    have := (hasSum_nat_add_iff' 1).2 (hasSum_cosh x)
    simpa using this
  have hr : x ^ 2 / 12 < 1 := by linarith
  have h2 : HasSum (fun n : ℕ => x ^ 2 / 2 * (x ^ 2 / 12) ^ n) (x ^ 2 / 2 * (1 - x ^ 2 / 12)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hr).mul_left _
  have fact : ∀ n : ℕ, (2 : ℝ) * 12 ^ n ≤ ((2 * (n + 1)).factorial : ℝ) := by
    intro n
    induction n with
    | zero => norm_num [Nat.factorial]
    | succ n ih =>
      rw [show 2 * (n + 1 + 1) = (2 * (n + 1) + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
      push_cast
      have a : (12 : ℝ) ≤ (2 * (n + 1) + 1 + 1) * (2 * (n + 1) + 1) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      calc (2 : ℝ) * (12 ^ n * 12) = 12 * (2 * 12 ^ n) := by ring
        _ ≤ ((2 * (n + 1) + 1 + 1) * (2 * (n + 1) + 1)) * ((2 * (n + 1)).factorial : ℝ) := by gcongr
        _ = _ := by ring
  have h3 : cosh x - 1 ≤ x ^ 2 / 2 * (1 - x ^ 2 / 12)⁻¹ := by
    refine hasSum_le (fun n => ?_) h1 h2
    have e : x ^ 2 / 2 * (x ^ 2 / 12) ^ n = x ^ (2 * (n + 1)) / (2 * 12 ^ n) := by
      rw [div_pow, ← pow_mul, mul_add, pow_add]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_left (by rw [pow_mul]; positivity) (by positivity) (fact n)
  have h4 : 0 < 1 - x ^ 2 / 12 := by linarith
  have h5 := mul_le_mul_of_nonneg_right h3 h4.le
  rw [mul_assoc, inv_mul_cancel₀ h4.ne'] at h5
  linarith

section
variable {x : ℝ} (hx : 0 < x)
include hx

theorem one_sub_pos : 0 < 1 - exp (-x) := by linarith [exp_neg_lt_one hx]

theorem A1_lower (h3 : x ≤ 3) : 1 / x ^ 2 - 1 / 12 ≤ exp (-x) / (1 - exp (-x)) ^ 2 := by
  have h := cosh_upper (x := x) (by nlinarith)
  have h1 := pow_pos (one_sub_pos hx) 2
  have y0 := exp_pos (-x)
  rw [show 1 / x ^ 2 - 1 / 12 = (1 - x ^ 2 / 12) / x ^ 2 by field_simp, div_le_div_iff₀ (by positivity) h1, sq_eq]
  nlinarith [mul_le_mul_of_nonneg_left h y0.le]

theorem lower_side : x ^ 2 * exp (-x) ≤ (1 - exp (-x)) ^ 2 := by
  have h : 1 + x ^ 2 / 2 ≤ cosh x := by
    have := sum_le_hasSum (range 2) (fun n _ => by rw [pow_mul]; positivity) (hasSum_cosh x)
    simpa [sum_range_succ] using this
  rw [sq_eq]
  nlinarith [exp_pos (-x), mul_le_mul_of_nonneg_left h (exp_pos (-x)).le]

theorem A1_upper : exp (-x) / (1 - exp (-x)) ^ 2 ≤ 1 / x ^ 2 := by
  rw [div_le_div_iff₀ (pow_pos (one_sub_pos hx) 2) (by positivity)]
  linarith [lower_side hx]

theorem A2_lower : 2 / x ^ 3 - 3 / x ^ 2 ≤
    2 * (exp (-x) / (1 - exp (-x)) ^ 3) - exp (-x) / (1 - exp (-x)) ^ 2 := by
  have h1 := A1_upper hx
  have hD := one_sub_pos hx
  have hle : 1 - exp (-x) ≤ x := by have := add_one_le_exp (-x); linarith
  have h2 : (1 - x) / x ^ 3 ≤ exp (-x) / (1 - exp (-x)) ^ 3 := by
    rcases le_total x 1 with h | h
    · exact div_le_div₀ (exp_pos _).le (by linarith) (by positivity) (pow_le_pow_left₀ hD.le hle 3)
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)
  have e : (1 - x) / x ^ 3 = 1 / x ^ 3 - 1 / x ^ 2 := by field_simp
  rw [e] at h2
  have e2 : 2 / x ^ 3 - 3 / x ^ 2 = 2 * (1 / x ^ 3 - 1 / x ^ 2) - 1 / x ^ 2 := by ring
  rw [e2]; linarith

theorem A3_upper : 6 * (exp (-x) / (1 - exp (-x)) ^ 4) - 6 * (exp (-x) / (1 - exp (-x)) ^ 3)
    + exp (-x) / (1 - exp (-x)) ^ 2 ≤ 6 / x ^ 4 + 1 / x ^ 2 := by
  have h1 := A1_upper hx
  have hD := one_sub_pos hx
  have h0 : 0 ≤ exp (-x) / (1 - exp (-x)) ^ 2 := by positivity
  have h2 := pow_le_pow_left₀ h0 h1 2
  have e : 6 * (exp (-x) / (1 - exp (-x)) ^ 4) - 6 * (exp (-x) / (1 - exp (-x)) ^ 3)
      = 6 * (exp (-x) / (1 - exp (-x)) ^ 2) ^ 2 := by field_simp; ring
  have e2 : 6 / x ^ 4 = 6 * (1 / x ^ 2) ^ 2 := by field_simp
  rw [e, e2]; linarith

theorem A4_upper (h3 : x ≤ 3) : exp (-x) / (1 - exp (-x)) ^ 5 ≤ 6561 / x ^ 5 := by
  have hD := one_sub_pos hx
  have a : x * exp (-(x / 2)) ≤ 1 - exp (-x) := by
    refine le_of_sq_le_sq ?_ hD.le
    rw [mul_pow, ← exp_nat_mul]
    refine le_trans (le_of_eq ?_) (lower_side hx)
    congr 2; push_cast; ring
  have b := pow_le_pow_left₀ (by positivity) a 5
  rw [mul_pow, ← exp_nat_mul] at b
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have c : 1 ≤ 6561 * exp ((5 : ℕ) * -(x / 2)) := by
    have c1 : exp (-8) ≤ exp ((5 : ℕ) * -(x / 2)) := exp_le_exp.2 (by push_cast; linarith)
    have c2 : exp 8 ≤ 6561 := by
      have : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      calc exp 1 ^ 8 ≤ 3 ^ 8 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) 8
        _ = _ := by norm_num
    have c3 : exp 8 * exp (-8) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-8)]
  have d : exp (-x) ≤ 1 := (exp_neg_lt_one hx).le
  calc exp (-x) * x ^ 5 ≤ 1 * x ^ 5 := by gcongr
    _ ≤ (6561 * exp ((5 : ℕ) * -(x / 2))) * x ^ 5 := by gcongr
    _ = 6561 * (x ^ 5 * exp ((5 : ℕ) * -(x / 2))) := by ring
    _ ≤ _ := by gcongr

end

end GraphicalPartitionsFormula
