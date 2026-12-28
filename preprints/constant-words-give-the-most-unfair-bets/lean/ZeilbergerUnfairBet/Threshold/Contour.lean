import ZeilbergerUnfairBet.Threshold.Sign
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The main term as an integral of real exponentials

The line of integration moves from `Im = 0` to `Im = - g / 2`.
-/

open MeasureTheory Set Filter Topology

namespace LittThreshold

/-- The integral on a horizontal line does not depend on the line, for a function that decays. -/
theorem integral_line {f : ℂ → ℂ} {h C : ℝ} (hh : 0 ≤ h)
    (hf : DifferentiableOn ℂ f {z | -h ≤ z.im ∧ z.im ≤ 0})
    (hC : ∀ z : ℂ, -h ≤ z.im → z.im ≤ 0 → 1 ≤ |z.re| → ‖f z‖ ≤ C / z.re ^ 2)
    (h0 : Integrable fun x : ℝ => f x) (h1 : Integrable fun x : ℝ => f (x - h * Complex.I)) :
    ∫ x : ℝ, f x = ∫ x : ℝ, f (x - h * Complex.I) := by
  have hsub : ∀ R : ℝ, 0 < R → (∫ x in (-R)..R, f (x - h * Complex.I)) - (∫ x in (-R)..R, f x) =
      -(Complex.I * ∫ y in (-h)..0, f (R + y * Complex.I)) + Complex.I * ∫ y in (-h)..0, f (-R + y * Complex.I) := by
    intro R hR
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (⟨-R, -h⟩ : ℂ) (⟨R, 0⟩ : ℂ)
      (hf.mono fun z hz => by
        simp only [Complex.mem_reProdIm, uIcc_of_le (show -h ≤ 0 by linarith)] at hz
        exact hz.2)
    simp only [smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_zero, zero_mul, add_zero, neg_mul] at this
    simp only [sub_eq_add_neg] at this ⊢
    linear_combination this
  have lim0 := intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have lim1 := intervalIntegral_tendsto_integral h1 tendsto_neg_atTop_atBot tendsto_id
  have side : ∀ s : ℝ, |s| = 1 → Tendsto (fun R : ℝ => ∫ y in (-h)..0, f (((s * R : ℝ) : ℂ) + y * Complex.I)) atTop (𝓝 0) := by
    intro s hs
    refine squeeze_zero_norm' (a := fun R => C / R ^ 2 * h) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with R hR
      have hsR : (s * R) ^ 2 = R ^ 2 := by rw [mul_pow, ← sq_abs s, hs]; ring
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -h) (b := 0) (C := C / R ^ 2)
        (f := fun y : ℝ => f (((s * R : ℝ) : ℂ) + y * Complex.I)) fun y hy => by
          rw [uIoc_of_le (by linarith)] at hy
          have := hC (((s * R : ℝ) : ℂ) + y * Complex.I) (by simpa using hy.1.le) (by simpa using hy.2)
            (by simp [abs_mul, hs, abs_of_pos (show 0 < R by linarith)]; exact hR)
          simpa [← Complex.ofReal_mul, hsR] using this
      rwa [show |0 - -h| = h by rw [sub_neg_eq_add, zero_add, abs_of_nonneg hh]] at this
    · have : Tendsto (fun R : ℝ => C / R ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
      simpa using this.mul_const h
  have l1 := side 1 (by simp)
  have l2 := side (-1) (by simp)
  have l3 : Tendsto (fun R : ℝ => (∫ x in (-R)..R, f (x - h * Complex.I)) - (∫ x in (-R)..R, f x)) atTop (𝓝 0) := by
    have := ((l1.const_mul Complex.I).neg).add (l2.const_mul Complex.I)
    simp only [mul_zero, neg_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [hsub R hR]
    simp
  have := tendsto_nhds_unique l3 (lim1.sub lim0)
  exact (sub_eq_zero.1 this.symm).symm

end LittThreshold
