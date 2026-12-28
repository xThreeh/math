import ZeilbergerUnfairBet.Threshold.Parts

/-!
# Two ways to bound the function of one bet by the function of another
-/

open MeasureTheory Set Filter Topology

namespace LittThreshold

/-- A bet against a constant word is not better than the conjectured one at another time. -/
theorem gap_le_gap {g h T2 E x U : ℝ} (hU : 0 ≤ U) (hg : g = h - U) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hg0 : 0 ≤ g) (hT1 : (1 + g) ^ 2 ≤ T2) (hT2 : T2 ≤ (1 + U + h) ^ 2) (hE : 0 ≤ E) (hx : 0 ≤ x) :
    gap g (Real.sqrt T2) (x * E) ≤ gap h (1 + h) (x * ((1 + h) ^ 2 * E / T2)) := by
  have hT0 : 0 < T2 := lt_of_lt_of_le (by positivity) hT1
  have hTs : Real.sqrt T2 ^ 2 = T2 := Real.sq_sqrt hT0.le
  have hs0 : 0 < Real.sqrt T2 := Real.sqrt_pos.2 hT0
  have hα : 0 < 1 + h := by linarith
  have hρ : 0 ≤ x * ((1 + h) ^ 2 * E / T2) := by positivity
  have hxE : 0 ≤ x * E := by positivity
  rw [gap, gap]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono ((exp_integrable hs0 hxE).sub (exp_integrable hs0 hxE))
    ((exp_integrable hα hρ).sub (exp_integrable hα hρ)) fun u => ?_
  refine sub_le_sub (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_le_exp.2 (neg_le_neg ?_)) <;> rw [hTs]
  · have e : x * ((1 + h) ^ 2 * E / T2) * (4 / ((1 + h) ^ 2 + (1 + h) ^ 2 * u ^ 2)) = x * E * (4 / (T2 * (1 + u ^ 2))) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) hxE
    nlinarith [sq_nonneg u]
  · have e : x * ((1 + h) ^ 2 * E / T2) * (4 / ((1 + h) ^ 2 + (1 - h) ^ 2 * u ^ 2)) =
        x * E * (4 / (T2 * ((1 + h) ^ 2 + (1 - h) ^ 2 * u ^ 2) / (1 + h) ^ 2)) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) hxE
    rw [div_le_iff₀ (by positivity)]
    have h1 : T2 * (1 - h) ^ 2 ≤ ((1 - g) * (1 + h)) ^ 2 := by
      calc T2 * (1 - h) ^ 2 ≤ (1 + U + h) ^ 2 * (1 - h) ^ 2 := by gcongr
        _ = ((1 + U + h) * (1 - h)) ^ 2 := by ring
        _ ≤ _ := by
            refine pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) ?_ 2
            rw [hg]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg u)]

/-- The density of a bet after the change of scale `v = √E w`. -/
noncomputable def rdens (g T2 E x w : ℝ) : ℝ :=
  Real.sqrt E * (2 * g * w ^ 2 / (1 - g ^ 2 + E * w ^ 2)) / (T2 / E + w ^ 2) ^ 2 * Real.exp (-(4 * x / (T2 / E + w ^ 2)))

theorem rdens_bound {g T2 E x : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hT : 0 < T2) (hE : 0 < E) (hx : 0 ≤ x) :
    Integrable (rdens g T2 E x) ∧ gap g (Real.sqrt T2) (x * E) ≤ 4 * x / Real.pi * ∫ w, rdens g T2 E x w := by
  have hTs : Real.sqrt T2 ^ 2 = T2 := Real.sq_sqrt hT.le
  have hs0 : 0 < Real.sqrt T2 := Real.sqrt_pos.2 hT
  have hr0 : 0 < Real.sqrt E := Real.sqrt_pos.2 hE
  have hr2 : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE.le
  have h1g : 0 < 1 - g ^ 2 := by nlinarith
  set f : ℝ → ℝ := fun v => 2 * g * v ^ 2 / (1 - g ^ 2 + v ^ 2) / (T2 + v ^ 2) ^ 2 * Real.exp (-(4 * (x * E) / (T2 + v ^ 2))) with hf
  have e : ∀ w, Real.sqrt E * f (Real.sqrt E * w) = E⁻¹ * rdens g T2 E x w := by
    intro w
    simp only [hf, rdens, mul_pow, hr2]
    have e1 : T2 + E * w ^ 2 = E * (T2 / E + w ^ 2) := by field_simp
    have h2 : 0 < T2 / E + w ^ 2 := by positivity
    have e2 : 4 * (x * E) / (E * (T2 / E + w ^ 2)) = 4 * x / (T2 / E + w ^ 2) := by field_simp
    rw [e1, e2]
    generalize T2 / E + w ^ 2 = D at h2
    have h3 : 1 - g ^ 2 + E * w ^ 2 ≠ 0 := by positivity
    field_simp
  have hfi : Integrable f := by
    have h0 : Integrable fun v : ℝ => (T2 + v ^ 2)⁻¹ := by
      have := (cauchy_scale (y := 0) hs0 hs0 le_rfl).1.const_mul (Real.sqrt T2)⁻¹
      refine this.congr (Eventually.of_forall fun v => ?_)
      have a1 : v ^ 2 + Real.sqrt T2 ^ 2 ≠ 0 := by positivity
      simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, one_mul]
      rw [← mul_div_assoc, inv_mul_cancel₀ hs0.ne', hTs, one_div, add_comm]
    refine (h0.const_mul (2 * g * T2⁻¹)).mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
    have hD : 0 < T2 + v ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    have a1 : Real.exp (-(4 * (x * E) / (T2 + v ^ 2))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ 4 * (x * E) / (T2 + v ^ 2) := by positivity
      linarith)
    have a2 : 2 * g * v ^ 2 / (1 - g ^ 2 + v ^ 2) ≤ 2 * g := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have a3 : ((T2 + v ^ 2) ^ 2)⁻¹ ≤ T2⁻¹ * (T2 + v ^ 2)⁻¹ := by
      rw [← mul_inv]; exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg v])
    have a4 : 0 ≤ 2 * g := by linarith
    calc f v ≤ 2 * g / (T2 + v ^ 2) ^ 2 * 1 := by simp only [hf]; gcongr
      _ = 2 * g * ((T2 + v ^ 2) ^ 2)⁻¹ := by rw [mul_one, div_eq_mul_inv]
      _ ≤ 2 * g * (T2⁻¹ * (T2 + v ^ 2)⁻¹) := by gcongr
      _ = _ := by ring
  have hri : Integrable (rdens g T2 E x) := by
    refine (((integrable_comp_mul_left_iff f hr0.ne').2 hfi).const_mul (E * Real.sqrt E)).congr (Eventually.of_forall fun w => ?_)
    simp only
    rw [mul_assoc, e w, ← mul_assoc, mul_inv_cancel₀ hE.ne', one_mul]
  refine ⟨hri, ?_⟩
  have h2 : ∫ v, f v = E⁻¹ * ∫ w, rdens g T2 E x w := by
    have h := Measure.integral_comp_mul_left f (Real.sqrt E)
    rw [abs_of_pos (inv_pos.2 hr0), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hr0.ne'] at h
    rw [← h, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => e u)
  rw [gap_parts hg0 hg1 hs0 (by positivity)]
  have h3 : ∫ v, dens g (Real.sqrt T2) (x * E) v ≤ ∫ v, f v := by
    refine integral_mono (dens_integrable g hs0 (by positivity)) hfi fun v => ?_
    simp only [dens, hf, hTs]
    have := PP_le hg0 hg1 v
    gcongr
  calc _ ≤ 4 * (x * E) / Real.pi * (E⁻¹ * ∫ w, rdens g T2 E x w) := by rw [← h2]; gcongr
    _ = _ := by field_simp

/-- The comparison of densities. -/
theorem gap_le_of_dens {g T2 E x h θ : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hT : 0 < T2) (hE : 0 < E) (hx : 0 ≤ x)
    (hh0 : 0 ≤ h) (hh1 : h < 1) (H : ∀ w, rdens g T2 E x w ≤ θ * dens h (1 + h) x w) :
    gap g (Real.sqrt T2) (x * E) ≤ θ * gap h (1 + h) x := by
  obtain ⟨h1, h2⟩ := rdens_bound hg0 hg1 hT hE hx
  refine h2.trans ?_
  rw [gap_parts hh0 hh1 (by linarith) hx]
  have h3 : ∫ w, rdens g T2 E x w ≤ θ * ∫ w, dens h (1 + h) x w := by
    rw [← integral_const_mul]
    exact integral_mono h1 ((dens_integrable h (by linarith) hx).const_mul θ) H
  calc _ ≤ 4 * x / Real.pi * (θ * ∫ w, dens h (1 + h) x w) := by gcongr
    _ = _ := by ring

/-- A bet with a small `g` has a small function. -/
theorem gap_le_small {g T2 E x : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hT : 0 < T2) (hE : 0 < E) (hx : 0 < x) :
    gap g (Real.sqrt T2) (x * E) ≤ 8 * g / Real.sqrt (E * x) := by
  have hTs : Real.sqrt T2 ^ 2 = T2 := Real.sq_sqrt hT.le
  have hs0 : 0 < Real.sqrt T2 := Real.sqrt_pos.2 hT
  have hy : 0 < x * E := by positivity
  set y := x * E with hyd
  set R := Real.sqrt (T2 + y) with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR2 : R ^ 2 = T2 + y := Real.sq_sqrt (by positivity)
  have h1g : 0 < 1 - g ^ 2 := by nlinarith
  obtain ⟨i1, e1⟩ := cauchy_scale (T := R) (c := R) (y := 0) hR0 hR0 le_rfl
  have e2 : ∫ v : ℝ, R / (v ^ 2 + R ^ 2) = Real.pi := by
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, one_mul, zero_mul] at e1
    rw [e1, integral_cauchy_const, mul_one]
  have i2 : Integrable fun v : ℝ => R / (v ^ 2 + R ^ 2) := by simpa using i1
  rw [gap_parts hg0 hg1 hs0 hy.le]
  have h3 : ∫ v, dens g (Real.sqrt T2) y v ≤ 2 * g / (y * R) * Real.pi := by
    rw [← e2, ← integral_const_mul]
    refine integral_mono (dens_integrable g hs0 hy.le) (i2.const_mul _) fun v => ?_
    simp only [dens, hTs]
    have hD : 0 < T2 + v ^ 2 := by positivity
    have a1 : v * PP g v ≤ 2 * g := (PP_le hg0 hg1 v).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg v])
    have a2 : Real.exp (-(4 * y / (T2 + v ^ 2))) ≤ (T2 + v ^ 2) ^ 2 / (y * (y + (T2 + v ^ 2))) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
      have b1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 4 * y / (T2 + v ^ 2) by positivity)
      have b2 : y * (y + (T2 + v ^ 2)) ≤ (T2 + v ^ 2) ^ 2 * (1 + 4 * y / (T2 + v ^ 2) + (4 * y / (T2 + v ^ 2)) ^ 2 / 2) := by
        generalize T2 + v ^ 2 = D at hD
        have : D ^ 2 * (1 + 4 * y / D + (4 * y / D) ^ 2 / 2) = D ^ 2 + 4 * y * D + 8 * y ^ 2 := by field_simp; ring
        rw [this]; nlinarith [mul_pos hy hD, sq_nonneg D, sq_nonneg y]
      exact b2.trans (mul_le_mul_of_nonneg_left b1 (by positivity))
    calc _ ≤ 2 * g / (T2 + v ^ 2) ^ 2 * ((T2 + v ^ 2) ^ 2 / (y * (y + (T2 + v ^ 2)))) := by gcongr
      _ = 2 * g / (y * R) * (R / (v ^ 2 + R ^ 2)) := by
          rw [hR2]
          have : v ^ 2 + (T2 + y) = y + (T2 + v ^ 2) := by ring
          rw [this]; field_simp
  have h4 : Real.sqrt (E * x) ≤ R := Real.sqrt_le_sqrt (by rw [hyd]; nlinarith)
  have h5 : 0 < Real.sqrt (E * x) := Real.sqrt_pos.2 (by positivity)
  calc _ ≤ 4 * y / Real.pi * (2 * g / (y * R) * Real.pi) := by gcongr
    _ = 8 * g / R := by have := Real.pi_pos; field_simp; ring
    _ ≤ _ := by gcongr

end LittThreshold
