import ZeilbergerUnfairBet.Threshold.Gap
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The main term for a large number of letters
-/

open MeasureTheory Set Filter Topology

namespace LittFixed

open LittThreshold

theorem inv_gauss {b : ℝ} (hb : 0 < b) : ∫ u : ℝ, (u ^ 2)⁻¹ * Real.exp (-(4 / (b ^ 2 * u ^ 2))) = b * (Real.sqrt Real.pi / 2) := by
  have h1 := integral_comp_abs (f := fun u : ℝ => (u ^ 2)⁻¹ * Real.exp (-(4 / (b ^ 2 * u ^ 2))))
  simp only [sq_abs] at h1
  rw [h1]
  have h2 := integral_comp_rpow_Ioi (fun w : ℝ => Real.exp (-(4 / b ^ 2) * w ^ 2)) (show (-1:ℝ) ≠ 0 by norm_num)
  rw [integral_gaussian_Ioi] at h2
  have h3 : ∫ u in Ioi (0:ℝ), (u ^ 2)⁻¹ * Real.exp (-(4 / (b ^ 2 * u ^ 2))) = Real.sqrt (Real.pi / (4 / b ^ 2)) / 2 := by
    rw [← h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : (0:ℝ) < u := hu
    have e1 : u ^ ((-1:ℝ) - 1) = (u ^ 2)⁻¹ := by
      rw [show ((-1:ℝ) - 1) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast]
    simp only [smul_eq_mul]
    rw [e1, Real.rpow_neg_one, abs_neg, abs_one, one_mul]
    congr 2
    field_simp
  rw [h3, show Real.pi / (4 / b ^ 2) = Real.pi * (b / 2) ^ 2 by field_simp; norm_num, Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_sq (by positivity)]
  ring

theorem tail_one {T b : ℝ} (hT : 0 < T) (hb : 0 < b) :
    Tendsto (fun y : ℝ => Real.sqrt y * ∫ s, Real.exp (-(y * (4 / (T ^ 2 + b ^ 2 * s ^ 2)))) ∂cauchy) atTop
      (𝓝 (b * (Real.sqrt Real.pi / 2))) := by
  rw [← inv_gauss hb]
  have e : (fun y : ℝ => Real.sqrt y * ∫ s, Real.exp (-(y * (4 / (T ^ 2 + b ^ 2 * s ^ 2)))) ∂cauchy) =ᶠ[atTop]
      fun y => ∫ u : ℝ, (y⁻¹ + u ^ 2)⁻¹ * Real.exp (-(4 / (T ^ 2 * y⁻¹ + b ^ 2 * u ^ 2))) := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
    have hs2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    rw [integral_cauchy]
    have h1 := Measure.integral_comp_mul_left (fun s : ℝ => (1 + s ^ 2)⁻¹ * Real.exp (-(y * (4 / (T ^ 2 + b ^ 2 * s ^ 2))))) (Real.sqrt y)
    rw [abs_of_pos (inv_pos.2 hs), smul_eq_mul] at h1
    have h2 : ∀ I : ℝ, Real.sqrt y * I = y * ((Real.sqrt y)⁻¹ * I) := fun I => by
      nth_rewrite 2 [← hs2]; field_simp
    rw [h2, ← h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have p1 : 0 < 1 + y * u ^ 2 := by positivity
    have p2 : 0 < T ^ 2 + b ^ 2 * (y * u ^ 2) := by positivity
    simp only [mul_pow, hs2]
    rw [← mul_assoc]
    congr 1
    · field_simp
    · congr 2; field_simp
  refine Tendsto.congr' e.symm ?_
  set K : ℝ := T ^ 2 + b ^ 2 with hK
  have hK0 : 0 < K := by positivity
  refine tendsto_integral_filter_of_dominated_convergence (fun u => (1 + K) * (1 + u ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y => (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with y hy
    refine Eventually.of_forall fun u => ?_
    have hy' : 0 < y⁻¹ := inv_pos.2 hy
    have hz : 0 < y⁻¹ + u ^ 2 := by positivity
    have hw : 0 < T ^ 2 * y⁻¹ + b ^ 2 * u ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : 4 / (K * (y⁻¹ + u ^ 2)) ≤ 4 / (T ^ 2 * y⁻¹ + b ^ 2 * u ^ 2) := by
      refine div_le_div_of_nonneg_left (by norm_num) hw ?_
      have : 0 ≤ b ^ 2 * y⁻¹ + T ^ 2 * u ^ 2 := by positivity
      rw [hK]; linarith
    have h2 : Real.exp (-(4 / (T ^ 2 * y⁻¹ + b ^ 2 * u ^ 2))) ≤ (1 + 4 / (K * (y⁻¹ + u ^ 2)))⁻¹ := by
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      linarith [Real.add_one_le_exp (4 / (T ^ 2 * y⁻¹ + b ^ 2 * u ^ 2))]
    calc _ ≤ (y⁻¹ + u ^ 2)⁻¹ * (1 + 4 / (K * (y⁻¹ + u ^ 2)))⁻¹ := by gcongr
      _ = K / (K * (y⁻¹ + u ^ 2) + 4) := by field_simp
      _ ≤ K / (K * u ^ 2 + 4) := by
          refine div_le_div_of_nonneg_left hK0.le (by positivity) ?_
          nlinarith
      _ ≤ _ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg (mul_nonneg hK0.le hK0.le) (sq_nonneg u)]
  · exact integrable_inv_one_add_sq.const_mul _
  · have h0 : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with u hu
    have hu2 : 0 < u ^ 2 := by positivity
    have hi : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have t1 : Tendsto (fun y : ℝ => (y⁻¹ + u ^ 2)⁻¹) atTop (𝓝 ((u ^ 2)⁻¹)) := by
      have := (hi.add_const (u ^ 2)).inv₀ (by simpa using hu)
      simpa using this
    have t2 : Tendsto (fun y : ℝ => T ^ 2 * y⁻¹ + b ^ 2 * u ^ 2) atTop (𝓝 (b ^ 2 * u ^ 2)) := by
      simpa using (hi.const_mul (T ^ 2)).add_const (b ^ 2 * u ^ 2)
    exact t1.mul ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.div t2 (by positivity)).neg))

/-- For many letters the main term is `g / (2 √(π y))`. -/
theorem gap_tail {g T : ℝ} (hT : 0 < T) (h0 : 0 ≤ g) (h1 : g < 1) :
    Tendsto (fun y : ℝ => Real.sqrt y * gap g T y) atTop (𝓝 (g / (2 * Real.sqrt Real.pi))) := by
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hp2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have h := ((tail_one hT (show 0 < 1 + g by linarith)).sub (tail_one hT (show 0 < 1 - g by linarith))).const_mul (2 * Real.pi)⁻¹
  have e : (2 * Real.pi)⁻¹ * ((1 + g) * (Real.sqrt Real.pi / 2) - (1 - g) * (Real.sqrt Real.pi / 2)) = g / (2 * Real.sqrt Real.pi) := by
    rw [← hp2, Real.sqrt_sq hp.le]; field_simp; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  rw [gap, integral_sub (exp_integrable hT hy) (exp_integrable hT hy)]
  ring

end LittFixed
