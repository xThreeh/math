import Mathlib

/-!
# Two estimates for the products of the note
-/

open Finset Real

namespace Forcibly

theorem exp_neg_lt_one {u : ℝ} (hu : 0 < u) : exp (-u) < 1 := by
  rw [← exp_zero]
  exact exp_lt_exp.2 (by linarith)

/-- `∏ (1 - e^{-kα})⁻¹ ≤ exp (π² / (6α))`. -/
theorem prod_le (α : ℝ) (hα : 0 < α) (N : ℕ) :
    ∏ i ∈ range N, 1 / (1 - exp (-α) ^ (i + 1)) ≤ exp (π ^ 2 / 6 / α) := by
  have hx0 : 0 < exp (-α) := exp_pos _
  have hx1 : exp (-α) < 1 := exp_neg_lt_one (by linarith)
  have hy : ∀ i : ℕ, exp (-α) ^ (i + 1) < 1 := fun i => pow_lt_one₀ hx0.le hx1 (by omega)
  have e : ∀ i ∈ range N, 1 / (1 - exp (-α) ^ (i + 1))
      = exp (-log (1 - exp (-α) ^ (i + 1))) := by
    intro i _
    rw [exp_neg (log _), exp_log (by linarith [hy i]), one_div]
  rw [prod_congr rfl e, ← exp_sum]
  refine exp_le_exp.2 ?_
  have h1 : HasSum (fun n : ℕ => ∑ i ∈ range N, (exp (-α) ^ (i + 1)) ^ (n + 1) / ((n : ℝ) + 1))
      (∑ i ∈ range N, -log (1 - exp (-α) ^ (i + 1))) := by
    refine hasSum_sum fun i _ => hasSum_pow_div_log_of_abs_lt_one ?_
    rw [abs_of_pos (pow_pos hx0 _)]
    exact hy i
  have h2 : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 / α) (π ^ 2 / 6 / α) := by
    refine HasSum.div_const ?_ α
    have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using this
  refine hasSum_le (fun n => ?_) h1 h2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set u : ℝ := α * ((n : ℝ) + 1) with hu
  have hu0 : 0 < u := by positivity
  have hz : ∀ i : ℕ, (exp (-α) ^ (i + 1)) ^ (n + 1) = exp (-u) * exp (-u) ^ i := by
    intro i
    rw [← pow_succ', ← pow_mul, mul_comm (i + 1), pow_mul, ← exp_nat_mul]
    congr 2
    push_cast
    rw [hu]; ring
  have hz1 : exp (-u) < 1 := exp_neg_lt_one (by linarith)
  have hgeom : ∑ i ∈ range N, exp (-u) ^ i ≤ 1 / (1 - exp (-u)) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    have := pow_nonneg (exp_pos (-u)).le N
    linarith
  have hkey : exp (-u) * (1 / (1 - exp (-u))) ≤ 1 / u := by
    rw [mul_one_div, div_le_div_iff₀ (by linarith) hu0]
    have h3 : exp (-u) * (u + 1) ≤ exp (-u) * exp u :=
      mul_le_mul_of_nonneg_left (add_one_le_exp u) (exp_pos _).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h3
    linarith
  rw [← sum_div, sum_congr rfl fun i _ => hz i, ← mul_sum]
  calc exp (-u) * (∑ i ∈ range N, exp (-u) ^ i) / ((n : ℝ) + 1)
      ≤ (1 / u) / ((n : ℝ) + 1) := by
        refine div_le_div_of_nonneg_right ?_ hn.le
        exact (mul_le_mul_of_nonneg_left hgeom (exp_pos _).le).trans hkey
    _ = 1 / ((n : ℝ) + 1) ^ 2 / α := by rw [hu]; field_simp

theorem one_sub_exp_lower {v : ℝ} (hv : 0 ≤ v) : v - v ^ 2 / 2 ≤ 1 - exp (-v) := by
  have h1 := quadratic_le_exp_of_nonneg hv
  have h2 : exp (-v) * exp v = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h3 : exp (-v) * (1 + v + v ^ 2 / 2) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans h2.le
  have h4 : 0 < 1 + v + v ^ 2 / 2 := by positivity
  have h5 : exp (-v) ≤ 1 - v + v ^ 2 / 2 := by
    by_contra hc
    have := mul_lt_mul_of_pos_right (not_le.1 hc) h4
    nlinarith [sq_nonneg (v ^ 2)]
  linarith

theorem prod_ratio (J : ℕ) :
    (∏ i ∈ range J, ((i : ℝ) + 1) / ((i : ℝ) + 1 + J)) * (Nat.centralBinom J : ℝ) = 1 := by
  have h1 : (∏ i ∈ range J, ((i : ℝ) + 1)) = (J.factorial : ℝ) := by
    rw [← prod_range_add_one_eq_factorial]; push_cast; rfl
  have h2 : (∏ i ∈ range J, ((i : ℝ) + 1 + J)) = (J.factorial : ℝ) * (Nat.centralBinom J : ℝ) := by
    have h := Nat.ascFactorial_eq_factorial_mul_choose J J
    rw [Nat.ascFactorial_eq_prod_range, ← two_mul] at h
    rw [Nat.centralBinom, ← Nat.cast_mul, ← h]
    push_cast
    exact prod_congr rfl fun i _ => by ring
  have h3 : (J.factorial : ℝ) ≠ 0 := by exact_mod_cast J.factorial_ne_zero
  have h4 : (Nat.centralBinom J : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero J
  rw [prod_div_distrib, h1, h2]
  field_simp

/-- The product of Lemma 5. -/
theorem ratio_le (α : ℝ) (hα : 0 < α) (J : ℕ) (hJ : 1 ≤ J) (h : α * (J : ℝ) ^ 2 ≤ 1 / 2) :
    ∏ i ∈ range J, (1 - exp (-α) ^ (i + 1)) / (1 - exp (-α) ^ (i + 1 + J))
      ≤ 4 * J / 4 ^ J := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJJ : α * J ≤ 1 / 2 := by nlinarith
  set q : ℝ := 1 - α * J with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have pw : ∀ k : ℕ, exp (-α) ^ k = exp (-(α * k)) := by
    intro k; rw [← exp_nat_mul]; congr 1; ring
  have fac : ∀ i ∈ range J, (1 - exp (-α) ^ (i + 1)) / (1 - exp (-α) ^ (i + 1 + J))
      ≤ ((i : ℝ) + 1) / ((i : ℝ) + 1 + J) * (1 / q) := by
    intro i hi
    have hiJ : (i : ℝ) + 1 ≤ J := by exact_mod_cast mem_range.1 hi
    rw [pw, pw]
    push_cast
    set v : ℝ := α * ((i : ℝ) + 1 + J) with hv
    have hv0 : 0 < v := by positivity
    have a1 : 1 - exp (-(α * ((i : ℝ) + 1))) ≤ α * ((i : ℝ) + 1) := by
      linarith [add_one_le_exp (-(α * ((i : ℝ) + 1)))]
    have a2 : v * q ≤ 1 - exp (-v) := by
      refine le_trans ?_ (one_sub_exp_lower hv0.le)
      have : v ≤ 2 * (α * J) := by rw [hv]; nlinarith
      rw [hq]; nlinarith
    have a3 : 0 < v * q := mul_pos hv0 hq0
    calc _ ≤ α * ((i : ℝ) + 1) / (v * q) := div_le_div₀ (by positivity) a1 a3 a2
      _ = _ := by rw [hv]; field_simp
  have nn : ∀ i ∈ range J, 0 ≤ (1 - exp (-α) ^ (i + 1)) / (1 - exp (-α) ^ (i + 1 + J)) := by
    intro i _
    have h1 : exp (-α) ≤ 1 := exp_le_one_iff.2 (by linarith)
    exact div_nonneg (sub_nonneg.2 (pow_le_one₀ (exp_pos _).le h1))
      (sub_nonneg.2 (pow_le_one₀ (exp_pos _).le h1))
  refine (prod_le_prod₀ nn fac).trans ?_
  rw [prod_mul_distrib, prod_const, card_range]
  have b1 : 1 / 2 ≤ q ^ J := by
    have := one_add_mul_le_pow (a := -(α * J)) (by linarith) J
    have e : 1 + -(α * J) = q := by rw [hq]; ring
    rw [e] at this
    nlinarith
  have b2 : (1 / q) ^ J ≤ 2 := by
    rw [one_div, inv_pow]
    calc (q ^ J)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) b1
      _ = 2 := by norm_num
  have cpos : (0 : ℝ) < Nat.centralBinom J := by exact_mod_cast Nat.centralBinom_pos J
  have b3 : (∏ i ∈ range J, ((i : ℝ) + 1) / ((i : ℝ) + 1 + J)) ≤ 2 * J / 4 ^ J := by
    have h4 : (4 : ℝ) ^ J ≤ 2 * J * Nat.centralBinom J := by
      exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom J hJ
    rw [eq_div_of_mul_eq cpos.ne' (prod_ratio J), div_le_div_iff₀ cpos (by positivity)]
    linarith
  refine (mul_le_mul b3 b2 (by positivity) (by positivity)).trans (le_of_eq ?_)
  ring

end Forcibly
