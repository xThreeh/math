import ZeilbergerUnfairBet.Threshold.Gap

/-!
# A lower bound for the threshold with two letters
-/

open MeasureTheory Set Filter Topology

namespace LittThreshold

theorem two_poly {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    18222 / 10000 * (1 + 3 / 5 * v + (3 / 5 * v) ^ 2 / 2 + (3 / 5 * v) ^ 3 * (2 / 9)) ^ 2 -
      (1 + 9 / 5 * v + (9 / 5 * v) ^ 2 / 2 + (9 / 5 * v) ^ 3 / 6 + (9 / 5 * v) ^ 4 / 24 + (9 / 5 * v) ^ 5 / 120 + (9 / 5 * v) ^ 6 / 720) ≤
      825 / 1000 + 162 / 100 * v - 226 / 100 * v ^ 2 := by
  have hz : 0 ≤ 1 - v := by linarith
  have e : 825 / 1000 + 162 / 100 * v - 226 / 100 * v ^ 2 -
      (18222 / 10000 * (1 + 3 / 5 * v + (3 / 5 * v) ^ 2 / 2 + (3 / 5 * v) ^ 3 * (2 / 9)) ^ 2 -
      (1 + 9 / 5 * v + (9 / 5 * v) ^ 2 / 2 + (9 / 5 * v) ^ 3 / 6 + (9 / 5 * v) ^ 4 / 24 + (9 / 5 * v) ^ 5 / 120 + (9 / 5 * v) ^ 6 / 720)) =
      (7/2500) * v ^ 0 * (1 - v) ^ 6 + (15627/12500) * v ^ 1 * (1 - v) ^ 5 + (266051/62500) * v ^ 2 * (1 - v) ^ 4 + (3115711/625000) * v ^ 3 * (1 - v) ^ 3 + (5368797/2500000) * v ^ 4 * (1 - v) ^ 2 + (8089537/31250000) * v ^ 5 * (1 - v) ^ 1 + (40646511/312500000) * v ^ 6 * (1 - v) ^ 0 := by ring
  rw [← sub_nonneg, e]; positivity

theorem exp_three_fifths : Real.exp (3 / 5) ≤ 18222 / 10000 := by
  have h := Real.exp_bound' (x := 3 / 5) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  refine h.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem two_point {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Real.exp (-(6 / 5 * u)) - Real.exp (-(9 / 5 * u)) ≤ Real.exp (-(9 / 5)) * (185 / 1000 + 29 / 10 * u - 226 / 100 * u ^ 2) := by
  have hv0 : 0 ≤ 1 - u := by linarith
  have hp := two_poly hv0 (by linarith)
  set v := 1 - u with hv
  have e1 : Real.exp (-(6 / 5 * u)) = Real.exp (-(9 / 5)) * (Real.exp (3 / 5) * Real.exp (3 / 5 * v) ^ 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hv]; push_cast; ring
  have e2 : Real.exp (-(9 / 5 * u)) = Real.exp (-(9 / 5)) * Real.exp (9 / 5 * v) := by
    rw [← Real.exp_add]; congr 1; rw [hv]; ring
  have b1 : Real.exp (3 / 5 * v) ≤ 1 + 3 / 5 * v + (3 / 5 * v) ^ 2 / 2 + (3 / 5 * v) ^ 3 * (2 / 9) := by
    have h := Real.exp_bound' (x := 3 / 5 * v) (by positivity) (by linarith) (n := 3) (by norm_num)
    refine h.trans (le_of_eq ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]; ring
  have b2 : 1 + 9 / 5 * v + (9 / 5 * v) ^ 2 / 2 + (9 / 5 * v) ^ 3 / 6 + (9 / 5 * v) ^ 4 / 24 + (9 / 5 * v) ^ 5 / 120 + (9 / 5 * v) ^ 6 / 720 ≤
      Real.exp (9 / 5 * v) := by
    have h := Real.sum_le_exp_of_nonneg (x := 9 / 5 * v) (by positivity) 7
    refine le_trans (le_of_eq ?_) h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have b3 : Real.exp (3 / 5) * Real.exp (3 / 5 * v) ^ 2 ≤
      18222 / 10000 * (1 + 3 / 5 * v + (3 / 5 * v) ^ 2 / 2 + (3 / 5 * v) ^ 3 * (2 / 9)) ^ 2 := by
    have := exp_three_fifths
    gcongr
  rw [e1, e2, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have : 185 / 1000 + 29 / 10 * u - 226 / 100 * u ^ 2 = 825 / 1000 + 162 / 100 * v - 226 / 100 * v ^ 2 := by rw [hv]; ring
  rw [this]; linarith

theorem inv_pow_integrable (n : ℕ) : Integrable (fun s : ℝ => ((1 + s ^ 2)⁻¹) ^ (n + 1)) := by
  refine integrable_inv_one_add_sq.mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
  have h : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])
  rw [Real.norm_of_nonneg (by positivity), pow_succ]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) h)

theorem inv_pow_integral (n : ℕ) : 2 * ((n:ℝ) + 1) * ∫ s : ℝ, ((1 + s ^ 2)⁻¹) ^ (n + 2) = (2 * n + 1) * ∫ s : ℝ, ((1 + s ^ 2)⁻¹) ^ (n + 1) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s * ((1 + s ^ 2)⁻¹) ^ (n + 1))
      (2 * ((n:ℝ) + 1) * ((1 + s ^ 2)⁻¹) ^ (n + 2) - (2 * n + 1) * ((1 + s ^ 2)⁻¹) ^ (n + 1)) s := by
    intro s
    have h0 : 1 + s ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * s) s := by simpa using ((hasDerivAt_id s).pow 2).const_add 1
    refine ((hasDerivAt_id s).mul ((h1.inv h0).pow (n + 1))).congr_deriv ?_
    simp only [id, Pi.inv_apply, Pi.pow_apply, Nat.add_sub_cancel]
    push_cast
    have e : s ^ 2 = (1 + s ^ 2) - 1 := by ring
    rw [pow_succ _ (n + 1), pow_succ _ n]
    field_simp
    ring
  have hl : ∀ F : Filter ℝ, Tendsto (fun s : ℝ => |s|) F atTop → Tendsto (fun s : ℝ => s * ((1 + s ^ 2)⁻¹) ^ (n + 1)) F (𝓝 0) := by
    intro F hF
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp hF)
    filter_upwards [hF.eventually_gt_atTop 0] with s hs
    have h : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), pow_succ]
    calc _ ≤ |s| * (1 * (1 + s ^ 2)⁻¹) := by gcongr; exact pow_le_one₀ (by positivity) h
      _ ≤ |s|⁻¹ := by
        rw [one_mul, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hs]
        nlinarith [sq_abs s]
  have i1 := (inv_pow_integrable (n + 1)).const_mul (2 * ((n:ℝ) + 1))
  have i2 := (inv_pow_integrable n).const_mul (2 * (n:ℝ) + 1)
  have h := integral_of_hasDerivAt_of_tendsto hd (i1.sub i2) (hl _ tendsto_abs_atBot_atTop) (hl _ tendsto_abs_atTop_atTop)
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul] at h
  linarith

theorem two_integrable {y : ℝ} (hy : 0 ≤ y) : Integrable (fun s : ℝ => Real.exp (-(y * (1 + s ^ 2)⁻¹))) cauchy := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_one_iff.2 ?_
  have : 0 ≤ y * (1 + s ^ 2)⁻¹ := by positivity
  linarith

theorem two_form {y : ℝ} (hy : 0 ≤ y) :
    gap 1 (1 + 1) y = (2 * Real.pi)⁻¹ * (∫ s, Real.exp (-(y * (1 + s ^ 2)⁻¹)) ∂cauchy - Real.pi * Real.exp (-y)) := by
  have h := integral_sub (two_integrable hy) (integrable_const (Real.exp (-y)))
  have k : ∀ s : ℝ, Real.exp (-(y * (4 / ((1 + 1) ^ 2 + (1 + 1) ^ 2 * s ^ 2)))) - Real.exp (-(y * (4 / ((1 + 1) ^ 2 + (1 - 1) ^ 2 * s ^ 2)))) =
      Real.exp (-(y * (1 + s ^ 2)⁻¹)) - Real.exp (-y) := by
    intro s
    have e1 : (4:ℝ) / ((1 + 1) ^ 2 + (1 + 1) ^ 2 * s ^ 2) = (1 + s ^ 2)⁻¹ := by
      have : 1 + s ^ 2 ≠ 0 := by positivity
      field_simp; ring
    have e2 : (4:ℝ) / ((1 + 1) ^ 2 + (1 - 1) ^ 2 * s ^ 2) = 1 := by norm_num
    rw [e1, e2, mul_one]
  rw [integral_cauchy_const] at h
  rw [← h, gap]
  simp only [k]

theorem two_lt : gap 1 (1 + 1) (6 / 5) < gap 1 (1 + 1) (9 / 5) := by
  have hpi := Real.pi_pos
  have m0 : ∫ s : ℝ, ((1 + s ^ 2)⁻¹) ^ (0 + 1) = Real.pi := by simp
  have m1 := inv_pow_integral 0
  have m2 := inv_pow_integral 1
  rw [m0] at m1
  norm_num at m1 m2
  rw [two_form (by norm_num), two_form (by norm_num)]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hT : ∫ s, (Real.exp (-(6 / 5 * (1 + s ^ 2)⁻¹)) - Real.exp (-(9 / 5 * (1 + s ^ 2)⁻¹))) ∂cauchy ≤
      Real.exp (-(9 / 5)) * (Real.pi * (7875 / 10000)) := by
    rw [integral_cauchy]
    have i0 := (inv_pow_integrable 0).const_mul (185 / 1000)
    have i1 := (inv_pow_integrable 1).const_mul (29 / 10)
    have i2 := (inv_pow_integrable 2).const_mul (226 / 100)
    have e : ∫ s : ℝ, Real.exp (-(9 / 5)) * (185 / 1000 * ((1 + s ^ 2)⁻¹) ^ (0 + 1) + 29 / 10 * ((1 + s ^ 2)⁻¹) ^ (1 + 1) - 226 / 100 * ((1 + s ^ 2)⁻¹) ^ (2 + 1)) =
        Real.exp (-(9 / 5)) * (Real.pi * (7875 / 10000)) := by
      have i3 : Integrable fun s : ℝ => 185 / 1000 * ((1 + s ^ 2)⁻¹) ^ (0 + 1) + 29 / 10 * ((1 + s ^ 2)⁻¹) ^ (1 + 1) := i0.add i1
      rw [integral_const_mul, integral_sub i3 i2, integral_add i0 i1, integral_const_mul, integral_const_mul, integral_const_mul, m0]
      congr 1
      norm_num
      linarith
    rw [← e]
    refine integral_mono_of_nonneg (Eventually.of_forall fun s => ?_) (((i0.add i1).sub i2).const_mul _) (Eventually.of_forall fun s => ?_)
    · refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
      have : 0 ≤ (1 + s ^ 2)⁻¹ := by positivity
      linarith
    · have h0 : 0 ≤ (1 + s ^ 2)⁻¹ := by positivity
      have h1 : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])
      refine (mul_le_mul_of_nonneg_left (two_point h0 h1) h0).trans (le_of_eq ?_)
      ring
  rw [integral_sub (two_integrable (by norm_num)) (two_integrable (by norm_num))] at hT
  have h1 : Real.exp (-(6 / 5)) = Real.exp (-(9 / 5)) * Real.exp (3 / 5) := by rw [← Real.exp_add]; norm_num
  have h2 : (17875:ℝ) / 10000 < Real.exp (3 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (x := 3 / 5) (by norm_num) 4
    refine lt_of_lt_of_le ?_ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h3 : Real.exp (-(9 / 5)) * (Real.pi * (7875 / 10000)) < Real.exp (-(9 / 5)) * (Real.pi * (Real.exp (3 / 5) - 1)) := by
    have := Real.exp_pos (-(9 / 5)); gcongr; linarith
  rw [h1]; linarith

end LittThreshold
