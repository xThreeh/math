import ZeilbergerUnfairBet.Threshold.Gap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# `gap` as the integral of a positive function
-/

open MeasureTheory Set Filter Topology

namespace LittThreshold

/-- `arctan (v / (1 - g)) - arctan (v / (1 + g))`. -/
noncomputable def PP (g v : ℝ) : ℝ := Real.arctan (v / (1 - g)) - Real.arctan (v / (1 + g))

/-- The positive function. -/
noncomputable def dens (g T y v : ℝ) : ℝ := v * PP g v / (T ^ 2 + v ^ 2) ^ 2 * Real.exp (-(4 * y / (T ^ 2 + v ^ 2)))

theorem PP_neg (g v : ℝ) : PP g (-v) = -PP g v := by simp only [PP, neg_div, Real.arctan_neg]; ring

theorem arctan_deriv {c : ℝ} (hc : 0 < c) (v : ℝ) : HasDerivAt (fun v => Real.arctan (v / c)) (c / (v ^ 2 + c ^ 2)) v := by
  have h := ((hasDerivAt_id v).div_const c).arctan
  refine h.congr_deriv ?_
  have : v ^ 2 + c ^ 2 ≠ 0 := by positivity
  simp only [id]
  field_simp; ring

/-- The change of scale `v = c u`. -/
theorem cauchy_scale {T c y : ℝ} (hT : 0 < T) (hc : 0 < c) (hy : 0 ≤ y) :
    Integrable (fun v : ℝ => Real.exp (-(4 * y / (T ^ 2 + v ^ 2))) * (c / (v ^ 2 + c ^ 2))) ∧
    ∫ v : ℝ, Real.exp (-(4 * y / (T ^ 2 + v ^ 2))) * (c / (v ^ 2 + c ^ 2)) =
      ∫ u, Real.exp (-(y * (4 / (T ^ 2 + c ^ 2 * u ^ 2)))) ∂cauchy := by
  set f : ℝ → ℝ := fun v => Real.exp (-(4 * y / (T ^ 2 + v ^ 2))) * (c / (v ^ 2 + c ^ 2)) with hf
  have e : ∀ u : ℝ, c * f (c * u) = (1 + u ^ 2)⁻¹ * Real.exp (-(y * (4 / (T ^ 2 + c ^ 2 * u ^ 2)))) := by
    intro u
    have h1 : 1 + u ^ 2 ≠ 0 := by positivity
    have h2 : (c * u) ^ 2 + c ^ 2 ≠ 0 := by positivity
    have h3 : 4 * y / (T ^ 2 + (c * u) ^ 2) = y * (4 / (T ^ 2 + c ^ 2 * u ^ 2)) := by rw [mul_pow]; ring
    simp only [hf]
    rw [h3]
    field_simp; ring
  have hi : Integrable fun u : ℝ => (1 + u ^ 2)⁻¹ * Real.exp (-(y * (4 / (T ^ 2 + c ^ 2 * u ^ 2)))) := by
    refine integrable_inv_one_add_sq.mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ y * (4 / (T ^ 2 + c ^ 2 * u ^ 2)) := by positivity
    linarith
  constructor
  · have h1 : Integrable fun u : ℝ => f (c * u) := by
      refine (hi.const_mul c⁻¹).congr (Eventually.of_forall fun u => ?_)
      simp only; rw [← e u, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    exact (integrable_comp_mul_left_iff f hc.ne').1 h1
  · have h := Measure.integral_comp_mul_left f c
    rw [abs_of_pos (inv_pos.2 hc), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hc.ne'] at h
    rw [← h, integral_cauchy, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => e u)

theorem PP_nonneg {g v : ℝ} (hg0 : 0 ≤ g) (hg : g < 1) (hv : 0 ≤ v) : 0 ≤ PP g v :=
  sub_nonneg.2 (Real.arctan_strictMono.monotone (div_le_div_of_nonneg_left hv (by linarith) (by linarith)))

theorem v_PP_nonneg {g : ℝ} (hg0 : 0 ≤ g) (hg : g < 1) (v : ℝ) : 0 ≤ v * PP g v := by
  rcases le_total 0 v with h | h
  · exact mul_nonneg h (PP_nonneg hg0 hg h)
  · have := mul_nonneg (neg_nonneg.2 h) (PP_nonneg hg0 hg (neg_nonneg.2 h))
    rw [PP_neg] at this; linarith

theorem PP_abs (g v : ℝ) : |PP g v| ≤ Real.pi := by
  have a1 := Real.arctan_lt_pi_div_two (v / (1 - g))
  have a2 := Real.neg_pi_div_two_lt_arctan (v / (1 - g))
  have a3 := Real.arctan_lt_pi_div_two (v / (1 + g))
  have a4 := Real.neg_pi_div_two_lt_arctan (v / (1 + g))
  rw [PP, abs_le]; constructor <;> linarith

theorem dens_nonneg {g T y : ℝ} (hg0 : 0 ≤ g) (hg : g < 1) (v : ℝ) : 0 ≤ dens g T y v :=
  mul_nonneg (div_nonneg (v_PP_nonneg hg0 hg v) (by positivity)) (Real.exp_pos _).le

theorem dens_integrable (g : ℝ) {T y : ℝ} (hT : 0 < T) (hy : 0 ≤ y) : Integrable (dens g T y) := by
  have h0 : Integrable fun v : ℝ => (T ^ 2 + v ^ 2)⁻¹ := by
    have := (cauchy_scale (y := 0) hT hT le_rfl).1.const_mul T⁻¹
    refine this.congr (Eventually.of_forall fun v => ?_)
    have : v ^ 2 + T ^ 2 ≠ 0 := by positivity
    have h2 : T ^ 2 + v ^ 2 ≠ 0 := by positivity
    simp; field_simp; ring
  refine (h0.const_mul (Real.pi * (1 / T))).mono' (Measurable.aestronglyMeasurable (by
    unfold dens PP
    fun_prop)) (Eventually.of_forall fun v => ?_)
  have hD : 0 < T ^ 2 + v ^ 2 := by positivity
  have h1 : |v| ≤ 1 / T * (T ^ 2 + v ^ 2) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hT]
    nlinarith [sq_abs v, sq_nonneg (|v| - T), abs_nonneg v]
  have h2 : Real.exp (-(4 * y / (T ^ 2 + v ^ 2))) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ 4 * y / (T ^ 2 + v ^ 2) := by positivity
    linarith)
  rw [Real.norm_eq_abs, dens, abs_mul, abs_div, abs_mul, Real.abs_exp, abs_of_pos (by positivity : 0 < (T ^ 2 + v ^ 2) ^ 2)]
  calc _ ≤ (1 / T * (T ^ 2 + v ^ 2)) * Real.pi / (T ^ 2 + v ^ 2) ^ 2 * 1 := by
        have := PP_abs g v
        gcongr
    _ = _ := by field_simp

/-- Integration by parts. -/
theorem gap_parts {g T y : ℝ} (hg0 : 0 ≤ g) (hg : g < 1) (hT : 0 < T) (hy : 0 ≤ y) :
    gap g T y = 4 * y / Real.pi * ∫ v, dens g T y v := by
  obtain ⟨i1, e1⟩ := cauchy_scale hT (show 0 < 1 + g by linarith) hy
  obtain ⟨i2, e2⟩ := cauchy_scale hT (show 0 < 1 - g by linarith) hy
  have hd : ∀ v : ℝ, HasDerivAt (fun v => Real.exp (-(4 * y / (T ^ 2 + v ^ 2))) * PP g v)
      (8 * y * dens g T y v - (Real.exp (-(4 * y / (T ^ 2 + v ^ 2))) * ((1 + g) / (v ^ 2 + (1 + g) ^ 2)) -
        Real.exp (-(4 * y / (T ^ 2 + v ^ 2))) * ((1 - g) / (v ^ 2 + (1 - g) ^ 2)))) v := by
    intro v
    have hD : T ^ 2 + v ^ 2 ≠ 0 := by positivity
    have d1 : HasDerivAt (fun v : ℝ => T ^ 2 + v ^ 2) (2 * v) v := by
      simpa using ((hasDerivAt_id v).pow 2).const_add (T ^ 2)
    have d2 := (((hasDerivAt_const v (4 * y)).div d1 hD).neg).exp
    have d3 : HasDerivAt (PP g) _ v := (arctan_deriv (show 0 < 1 - g by linarith) v).sub (arctan_deriv (show 0 < 1 + g by linarith) v)
    refine (d2.mul d3).congr_deriv ?_
    simp only [dens, Pi.neg_apply, Pi.div_apply]
    ring
  have i3 : Integrable fun v : ℝ => Real.exp (-(4 * y / (T ^ 2 + v ^ 2))) * ((1 + g) / (v ^ 2 + (1 + g) ^ 2)) -
      Real.exp (-(4 * y / (T ^ 2 + v ^ 2))) * ((1 - g) / (v ^ 2 + (1 - g) ^ 2)) := i1.sub i2
  have hi := ((dens_integrable g hT hy).const_mul (8 * y)).sub i3
  have lim : ∀ {F : Filter ℝ} {L : ℝ}, Tendsto (fun v => PP g v) F (𝓝 0) →
      Tendsto (fun v => Real.exp (-(4 * y / (T ^ 2 + v ^ 2))) * PP g v) F (𝓝 0) := by
    intro F _ h
    refine squeeze_zero_norm (fun v => ?_) (by simpa using h.abs)
    rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ 4 * y / (T ^ 2 + v ^ 2) := by positivity
    linarith
  have t1 : Tendsto (fun v => PP g v) atTop (𝓝 0) := by
    have a := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const (show 0 < 1 - g by linarith))
    have b := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const (show 0 < 1 + g by linarith))
    have := a.sub b
    rw [sub_self] at this; exact this
  have t2 : Tendsto (fun v => PP g v) atBot (𝓝 0) := by
    have a := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atBot_div_const (show 0 < 1 - g by linarith))
    have b := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atBot_div_const (show 0 < 1 + g by linarith))
    have := a.sub b
    rw [sub_self] at this; exact this
  have h := integral_of_hasDerivAt_of_tendsto hd hi (lim (L := 0) t2) (lim (L := 0) t1)
  rw [sub_self, integral_sub ((dens_integrable g hT hy).const_mul _) i3, integral_const_mul,
    integral_sub i1 i2, e1, e2] at h
  rw [gap, integral_sub (exp_integrable hT hy) (exp_integrable hT hy)]
  have hpi := Real.pi_pos
  rw [← sub_eq_zero.1 h]
  field_simp; ring

theorem PP_eq {g v : ℝ} (hg0 : 0 ≤ g) (hg : g < 1) (hv : 0 ≤ v) : PP g v = Real.arctan (2 * g * v / (1 - g ^ 2 + v ^ 2)) := by
  have h1 : 0 < 1 - g := by linarith
  have h2 : 0 < 1 + g := by linarith
  have h3 : 0 < 1 - g ^ 2 + v ^ 2 := by nlinarith [sq_nonneg v]
  have h4 : v / (1 - g) * -(v / (1 + g)) < 1 := by
    have : 0 ≤ v / (1 - g) * (v / (1 + g)) := by positivity
    linarith [neg_mul_eq_mul_neg (v / (1 - g)) (v / (1 + g))]
  rw [PP, sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add h4]
  congr 1
  have h5 : 1 - v / (1 - g) * -(v / (1 + g)) = (1 - g ^ 2 + v ^ 2) / ((1 - g) * (1 + g)) := by field_simp; ring
  rw [h5]
  field_simp; ring

theorem arctan_le {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  have : MonotoneOn (fun t => t - Real.arctan t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun x _ => ((hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)).differentiableAt.differentiableWithinAt) fun x _ => ?_
    have h : HasDerivAt (fun t => t - Real.arctan t) (1 - 1 / (1 + x ^ 2)) x := (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
    rw [h.deriv, sub_nonneg, div_le_one (by positivity)]
    nlinarith [sq_nonneg x]
  have := this self_mem_Ici ht ht
  simp at this; linarith

theorem le_arctan {t : ℝ} (ht : 0 ≤ t) : t / (1 + t ^ 2 / 3) ≤ Real.arctan t := by
  have : MonotoneOn (fun t => Real.arctan t - t / (1 + t ^ 2 / 3)) (Ici 0) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t => Real.arctan t - t / (1 + t ^ 2 / 3))
        (1 / (1 + x ^ 2) - (1 - x ^ 2 / 3) / (1 + x ^ 2 / 3) ^ 2) x := by
      intro x
      have h1 : 1 + x ^ 2 / 3 ≠ 0 := by positivity
      have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / 3) (2 * x / 3) x := by
        simpa using (((hasDerivAt_id x).pow 2).div_const 3).const_add 1
      refine ((Real.hasDerivAt_arctan x).sub ((hasDerivAt_id x).div h2 h1)).congr_deriv ?_
      simp only [id]; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x _ => ?_
    rw [(hd x).deriv, sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]
  have := this self_mem_Ici ht ht
  simp at this; linarith

/-- Upper bound for the weight. -/
theorem PP_le {g : ℝ} (hg0 : 0 ≤ g) (hg : g < 1) (v : ℝ) : v * PP g v ≤ 2 * g * v ^ 2 / (1 - g ^ 2 + v ^ 2) := by
  have key : ∀ v : ℝ, 0 ≤ v → v * PP g v ≤ 2 * g * v ^ 2 / (1 - g ^ 2 + v ^ 2) := by
    intro v hv
    have h3 : 0 < 1 - g ^ 2 + v ^ 2 := by nlinarith [sq_nonneg v]
    rw [PP_eq hg0 hg hv]
    refine (mul_le_mul_of_nonneg_left (arctan_le (by positivity)) hv).trans (le_of_eq (by ring))
  rcases le_total 0 v with h | h
  · exact key v h
  · have := key (-v) (by linarith)
    rw [PP_neg, neg_mul_neg, neg_sq] at this; exact this

/-- Lower bound for the weight. -/
theorem le_PP {g : ℝ} (hg0 : 0 ≤ g) (hg : g < 1) (v : ℝ) : 2 * g * v ^ 2 / (1 + g ^ 2 / 3 + v ^ 2) ≤ v * PP g v := by
  have key : ∀ v : ℝ, 0 ≤ v → 2 * g * v ^ 2 / (1 + g ^ 2 / 3 + v ^ 2) ≤ v * PP g v := by
    intro v hv
    have h3 : 0 < 1 - g ^ 2 + v ^ 2 := by nlinarith [sq_nonneg v]
    rw [PP_eq hg0 hg hv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_arctan (by positivity)) hv)
    have e : v * (2 * g * v / (1 - g ^ 2 + v ^ 2) / (1 + (2 * g * v / (1 - g ^ 2 + v ^ 2)) ^ 2 / 3)) =
        2 * g * v ^ 2 * (1 - g ^ 2 + v ^ 2) / ((1 - g ^ 2 + v ^ 2) ^ 2 + 4 * g ^ 2 * v ^ 2 / 3) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 0 ≤ 2 * g * v ^ 2 := by positivity
    have h5 : (1 - g ^ 2 + v ^ 2) ^ 2 + 4 * g ^ 2 * v ^ 2 / 3 ≤ (1 - g ^ 2 + v ^ 2) * (1 + g ^ 2 / 3 + v ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg g) (show 0 ≤ 1 - g ^ 2 by nlinarith)]
    calc _ ≤ 2 * g * v ^ 2 * ((1 - g ^ 2 + v ^ 2) * (1 + g ^ 2 / 3 + v ^ 2)) := mul_le_mul_of_nonneg_left h5 h4
      _ = _ := by ring
  rcases le_total 0 v with h | h
  · exact key v h
  · have := key (-v) (by linarith)
    rw [PP_neg, neg_mul_neg, neg_sq] at this; exact this

end LittThreshold
