import GraphicalPartitionsFormula.Column
import GraphicalPartitionsFormula.Boltzmann

/-! # The number of partitions of the numbers up to `n` is `O(n ^ (-1/4) exp (π √(2n/3)))` -/

open Finset Real

namespace GraphicalPartitionsFormula

theorem geometric_le {u : ℝ} (hu : 0 < u) :
    exp (-u) / (1 - exp (-u)) ≤ 1 / u - if u ≤ 1 then 1 / 2 - u / 4 else 0 := by
  have h1 := quadratic_le_exp_of_nonneg hu.le
  have h2 : exp (-u) * exp u = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have y0 := exp_pos (-u)
  have y1 := exp_neg_lt_one hu
  have h3 : exp (-u) * (1 + u + u ^ 2 / 2) ≤ 1 := (mul_le_mul_of_nonneg_left h1 y0.le).trans h2.le
  have h4 : exp (-u) / (1 - exp (-u)) ≤ 1 / (u + u ^ 2 / 2) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  refine h4.trans ?_
  split_ifs with h
  · have e : 1 / u - (1 / 2 - u / 4) = (4 - 2 * u + u ^ 2) / (4 * u) := by field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hu 3, pow_pos hu 4]
  · rw [sub_zero]
    exact one_div_le_one_div_of_le hu (by nlinarith [sq_nonneg u])

/-- `∏ (1 - e^{-iα})⁻¹ ≤ 2 √α exp (π² / (6α))`. -/
theorem prod_le {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∏ i ∈ range N, 1 / (1 - exp (-α) ^ (i + 1)) ≤ 2 * √α * exp (π ^ 2 / 6 / α) := by
  have hx0 : 0 < exp (-α) := exp_pos _
  have hx1 : exp (-α) < 1 := exp_neg_lt_one hα
  have hy : ∀ i : ℕ, exp (-α) ^ (i + 1) < 1 := fun i => pow_lt_one₀ hx0.le hx1 (by omega)
  have e : ∀ i ∈ range N, 1 / (1 - exp (-α) ^ (i + 1)) = exp (-log (1 - exp (-α) ^ (i + 1))) := by
    intro i _
    rw [exp_neg (log _), exp_log (by linarith [hy i]), one_div]
  rw [prod_congr rfl e, ← exp_sum]
  set M := ⌊1 / α⌋₊ with hM
  have hM1 : (M : ℝ) * α ≤ 1 := (le_div_iff₀ hα).1 (Nat.floor_le (by positivity))
  have hM2 : 1 / α ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one (1 / α)).le
  let c : ℕ → ℝ := fun n => if n < M then 1 / 2 * (1 / ((n : ℝ) + 1)) - α / 4 else 0
  have s1 : HasSum (fun n : ℕ => ∑ i ∈ range N, (exp (-α) ^ (i + 1)) ^ (n + 1) / ((n : ℝ) + 1))
      (∑ i ∈ range N, -log (1 - exp (-α) ^ (i + 1))) := by
    refine hasSum_sum fun i _ => hasSum_pow_div_log_of_abs_lt_one ?_
    rw [abs_of_pos (pow_pos hx0 _)]
    exact hy i
  have s2 : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 / α) (π ^ 2 / 6 / α) := by
    refine HasSum.div_const ?_ α
    have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using this
  have s3 : HasSum c (∑ n ∈ range M, c n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => if_neg fun h => hn (mem_range.2 h)
  have key : ∑ i ∈ range N, -log (1 - exp (-α) ^ (i + 1)) ≤ π ^ 2 / 6 / α - ∑ n ∈ range M, c n := by
    refine hasSum_le (fun n => ?_) s1 (s2.sub s3)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set u : ℝ := α * ((n : ℝ) + 1) with hu
    have hu0 : 0 < u := by positivity
    have hz : ∀ i : ℕ, (exp (-α) ^ (i + 1)) ^ (n + 1) = exp (-u) * exp (-u) ^ i := by
      intro i
      rw [← pow_succ', ← pow_mul, mul_comm (i + 1), pow_mul, ← exp_nat_mul]
      congr 2
      push_cast
      rw [hu]; ring
    have hz1 : exp (-u) < 1 := exp_neg_lt_one hu0
    have hgeom : ∑ i ∈ range N, exp (-u) ^ i ≤ 1 / (1 - exp (-u)) :=
      Diagram.geom_le (exp_pos _).le hz1 N
    have hkey : exp (-u) * (1 / (1 - exp (-u))) ≤ 1 / u - if u ≤ 1 then 1 / 2 - u / 4 else 0 := by
      rw [mul_one_div]; exact geometric_le hu0
    have hif : (if n < M then (1 : ℝ) / 2 - u / 4 else 0) ≤ if u ≤ 1 then 1 / 2 - u / 4 else 0 := by
      split_ifs with a b b
      · exact le_rfl
      · refine absurd ?_ b
        have : (n : ℝ) + 1 ≤ M := by exact_mod_cast a
        nlinarith
      · linarith
      · exact le_rfl
    rw [← sum_div, sum_congr rfl fun i _ => hz i, ← mul_sum]
    calc exp (-u) * (∑ i ∈ range N, exp (-u) ^ i) / ((n : ℝ) + 1)
        ≤ (1 / u - if n < M then (1 : ℝ) / 2 - u / 4 else 0) / ((n : ℝ) + 1) := by
          refine div_le_div_of_nonneg_right ?_ hn.le
          have := mul_le_mul_of_nonneg_left hgeom (exp_pos (-u)).le
          linarith
      _ = 1 / ((n : ℝ) + 1) ^ 2 / α - c n := by
          simp only [c]
          split_ifs
          · rw [hu]; field_simp
          · rw [hu]; field_simp; ring
  have hc : -(1 / 2 * log α) - 1 / 4 ≤ ∑ n ∈ range M, c n := by
    have e1 : ∑ n ∈ range M, c n = 1 / 2 * ∑ n ∈ range M, 1 / ((n : ℝ) + 1) - M * (α / 4) := by
      rw [sum_congr rfl fun n hn => if_pos (mem_range.1 hn), sum_sub_distrib, ← mul_sum, sum_const, card_range,
        nsmul_eq_mul]
    have e2 : log ((M : ℝ) + 1) ≤ ∑ n ∈ range M, 1 / ((n : ℝ) + 1) := by
      have := log_add_one_le_harmonic M
      simpa [harmonic, one_div] using this
    have e3 : -log α ≤ log ((M : ℝ) + 1) := by
      rw [← log_inv, ← one_div]; exact log_le_log (by positivity) hM2
    rw [e1]; linarith
  have h2 : exp (1 / 4) ≤ 2 := by
    have a : exp (1 / 4) ^ 4 = exp 1 := by rw [← exp_nat_mul]; norm_num
    by_contra hc
    have : (2 : ℝ) ^ 4 < exp (1 / 4) ^ 4 := pow_lt_pow_left₀ (not_le.1 hc) (by norm_num) (by norm_num)
    linarith [exp_one_lt_d9]
  have h3 : √α = exp (1 / 2 * log α) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hα]; congr 1; ring
  calc exp (∑ i ∈ range N, -log (1 - exp (-α) ^ (i + 1)))
      ≤ exp (1 / 4 + 1 / 2 * log α + π ^ 2 / 6 / α) := exp_le_exp.2 (by linarith)
    _ = exp (1 / 4) * √α * exp (π ^ 2 / 6 / α) := by rw [exp_add, exp_add, h3]
    _ ≤ _ := by gcongr

end GraphicalPartitionsFormula
