import ZeilbergerUnfairBet.Threshold.Rival

/-!
# Comparison of `gap` for different parameters, at every time
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

variable {g h T2 E x : ℝ}

theorem arctan_mul_le {k t : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1) (ht : 0 ≤ t) : k * Real.arctan t ≤ Real.arctan (k * t) := by
  have hm : MonotoneOn (fun t => Real.arctan (k * t) - k * Real.arctan t) (Ici 0) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t => Real.arctan (k * t) - k * Real.arctan t) (1 / (1 + (k * x) ^ 2) * (k * 1) - k * (1 / (1 + x ^ 2))) x :=
      fun x => (((hasDerivAt_id x).const_mul k).arctan).sub ((Real.hasDerivAt_arctan x).const_mul k)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x _ => ?_
    rw [(hd x).deriv, mul_one, mul_comm, ← mul_sub]
    refine mul_nonneg hk (sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) ?_))
    have : (k * x) ^ 2 ≤ 1 * x ^ 2 := by rw [mul_pow]; gcongr; exact pow_le_one₀ hk hk1
    linarith
  have := hm self_mem_Ici ht ht
  simp at this
  linarith

/-- The change of scale. -/
theorem gap_scale (hg0 : 0 ≤ g) (hg1 : g < 1) (hh0 : 0 ≤ h) (hh1 : h < 1) (hT : 0 < T2) (hE : 0 ≤ E) (hx : 0 ≤ x) {ρ : ℝ}
    (H : ∀ w, 0 ≤ w → PP g (Real.sqrt T2 / (1 + h) * w) ≤ ρ * PP h w) :
    gap g (Real.sqrt T2) (x * E) ≤ ρ * gap h (1 + h) (x * ((1 + h) ^ 2 * E / T2)) := by
  have hs0 : 0 < Real.sqrt T2 := Real.sqrt_pos.2 hT
  have hTs : Real.sqrt T2 ^ 2 = T2 := Real.sq_sqrt hT.le
  have h1 : 0 < 1 + h := by linarith
  set lam := Real.sqrt T2 / (1 + h) with hlam
  have hl0 : 0 < lam := by positivity
  have hl2 : lam ^ 2 * (1 + h) ^ 2 = T2 := by rw [hlam]; field_simp; exact hTs
  rw [gap_parts hg0 hg1 hs0 (by positivity), gap_parts hh0 hh1 h1 (by positivity)]
  have e1 : ∫ v, dens g (Real.sqrt T2) (x * E) v = lam * ∫ w, dens g (Real.sqrt T2) (x * E) (lam * w) := by
    have h := Measure.integral_comp_mul_left (dens g (Real.sqrt T2) (x * E)) lam
    rw [abs_of_pos (inv_pos.2 hl0), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hl0.ne'] at h
    exact h.symm
  have hw : ∀ w, 0 ≤ w → w * PP g (lam * w) ≤ ρ * (w * PP h w) := fun w hw => by
    nlinarith [mul_le_mul_of_nonneg_left (H w hw) hw]
  have hw' : ∀ w, w * PP g (lam * w) ≤ ρ * (w * PP h w) := fun w => by
    rcases le_total 0 w with a | a
    · exact hw w a
    · have := hw (-w) (by linarith)
      rw [mul_neg, PP_neg, PP_neg] at this; linarith
  have e2 : ∀ w, lam * dens g (Real.sqrt T2) (x * E) (lam * w) ≤ ρ / lam ^ 2 * dens h (1 + h) (x * ((1 + h) ^ 2 * E / T2)) w := by
    intro w
    have hD : 0 < (1 + h) ^ 2 + w ^ 2 := by positivity
    have a1 : T2 + (lam * w) ^ 2 = lam ^ 2 * ((1 + h) ^ 2 + w ^ 2) := by rw [← hl2]; ring
    have a2 : 4 * (x * E) / (lam ^ 2 * ((1 + h) ^ 2 + w ^ 2)) = 4 * (x * ((1 + h) ^ 2 * E / T2)) / ((1 + h) ^ 2 + w ^ 2) := by
      rw [← hl2]; field_simp
    rw [dens, dens, hTs, a1, a2]
    have he := (Real.exp_pos (-(4 * (x * ((1 + h) ^ 2 * E / T2)) / ((1 + h) ^ 2 + w ^ 2)))).le
    set e := Real.exp (-(4 * (x * ((1 + h) ^ 2 * E / T2)) / ((1 + h) ^ 2 + w ^ 2)))
    set D := (1 + h) ^ 2 + w ^ 2
    have e3 : lam * (lam * w * PP g (lam * w) / (lam ^ 2 * D) ^ 2 * e) = (w * PP g (lam * w)) * ((lam ^ 2)⁻¹ * (D ^ 2)⁻¹ * e) := by
      field_simp
    have e4 : ρ / lam ^ 2 * (w * PP h w / D ^ 2 * e) = (ρ * (w * PP h w)) * ((lam ^ 2)⁻¹ * (D ^ 2)⁻¹ * e) := by
      field_simp
    rw [e3, e4]
    exact mul_le_mul_of_nonneg_right (hw' w) (by positivity)
  have i1 : Integrable fun w => lam * dens g (Real.sqrt T2) (x * E) (lam * w) :=
    ((integrable_comp_mul_left_iff _ hl0.ne').2 (dens_integrable g hs0 (by positivity))).const_mul _
  have i2 : Integrable fun w => ρ / lam ^ 2 * dens h (1 + h) (x * ((1 + h) ^ 2 * E / T2)) w :=
    (dens_integrable h h1 (by positivity)).const_mul _
  have e5 := integral_mono i1 i2 e2
  rw [integral_const_mul, integral_const_mul] at e5
  rw [e1]
  refine (mul_le_mul_of_nonneg_left e5 (by positivity)).trans (le_of_eq ?_)
  rw [← hl2]; field_simp

/-- `gap h (1 + h) y / y` does not increase. -/
theorem gap_div (hh0 : 0 ≤ h) (hh1 : h < 1) {y y' : ℝ} (hy : 0 ≤ y) (hyy : y ≤ y') :
    y * gap h (1 + h) y' ≤ y' * gap h (1 + h) y := by
  have h1 : 0 < 1 + h := by linarith
  have hy' := hy.trans hyy
  rw [gap_parts hh0 hh1 h1 hy, gap_parts hh0 hh1 h1 hy']
  have := integral_mono (dens_integrable h h1 hy') (dens_integrable h h1 hy) fun v => by
    simp only [dens]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (div_nonneg (v_PP_nonneg hh0 hh1 v) (by positivity))
    gcongr
  have h2 : 0 ≤ y * y' * (4 / Real.pi) := by positivity
  have h3 := mul_le_mul_of_nonneg_left this h2
  calc _ = y * y' * (4 / Real.pi) * ∫ v, dens h (1 + h) y' v := by ring
    _ ≤ _ := h3
    _ = _ := by ring

theorem gap_nonneg (hh0 : 0 ≤ h) (hh1 : h < 1) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ gap h (1 + h) y := by
  rw [gap_parts hh0 hh1 (by linarith) hy]
  exact mul_nonneg (by positivity) (integral_nonneg fun v => dens_nonneg hh0 hh1 v)

/-- For `h ≤ 1 / 2`, `y * gap h (1 + h) y` increases. -/
theorem gap_mul (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 2) {y y' : ℝ} (hy : 0 < y) (hyy : y ≤ y') :
    y * gap h (1 + h) y ≤ y' * gap h (1 + h) y' := by
  have h1 : 0 < 1 + h := by linarith
  have hh2 : h < 1 := by linarith
  have hy' := hy.trans_le hyy
  set r := y' / y with hr
  have hr1 : 1 ≤ r := by rw [hr, one_le_div hy]; exact hyy
  have hyr : y' = r * y := by rw [hr]; field_simp
  have hr0 : 0 < r := by linarith
  -- twice the integral on the half line
  have hev : ∀ y, 0 ≤ y → ∫ v, dens h (1 + h) y v = 2 * ∫ v in Ioi 0, dens h (1 + h) y v := by
    intro y _
    have := integral_comp_abs (f := dens h (1 + h) y)
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    rcases abs_choice v with a | a <;> simp only [a]
    simp only [dens, PP_neg, neg_mul_neg, neg_sq]
  set φ : ℝ → ℝ := fun w => Real.sqrt (r * w ^ 2 + (r - 1) * (1 + h) ^ 2) with hφ
  have hr2 : 0 ≤ (r - 1) * (1 + h) ^ 2 := mul_nonneg (by linarith) (by positivity)
  have hφ0 : ∀ w, 0 < w → 0 < r * w ^ 2 + (r - 1) * (1 + h) ^ 2 := fun w hw => by
    have : 0 < r * w ^ 2 := by positivity
    linarith
  have hφs : ∀ w, 0 < w → φ w ^ 2 = r * w ^ 2 + (r - 1) * (1 + h) ^ 2 := fun w hw => Real.sq_sqrt (hφ0 w hw).le
  have hφp : ∀ w, 0 < w → 0 < φ w := fun w hw => Real.sqrt_pos.2 (hφ0 w hw)
  have hφw : ∀ w, 0 < w → w ≤ φ w := fun w hw => by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg w]
  have hd : ∀ w ∈ Ioi (0:ℝ), HasDerivWithinAt φ (r * w / φ w) (Ioi 0) w := fun w hw => by
    have hw : 0 < w := hw
    have a : HasDerivAt (fun w : ℝ => r * w ^ 2 + (r - 1) * (1 + h) ^ 2) (r * (2 * w)) w := by
      have := (((hasDerivAt_id w).pow 2).const_mul r).add_const ((r - 1) * (1 + h) ^ 2)
      simpa using this
    refine ((a.sqrt (hφ0 w hw).ne').congr_deriv ?_).hasDerivWithinAt
    simp only [hφ]; field_simp
  have hinj : InjOn φ (Ioi 0) := by
    intro a ha b hb hab
    have ha : 0 < a := ha
    have hb : 0 < b := hb
    have : φ a ^ 2 = φ b ^ 2 := by rw [hab]
    rw [hφs a ha, hφs b hb] at this
    have h3 : a ^ 2 = b ^ 2 := mul_left_cancel₀ hr0.ne' (by linarith)
    exact (pow_left_inj₀ ha.le hb.le two_ne_zero).1 h3
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj (dens h (1 + h) y')
  have hii := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj (dens h (1 + h) y')
  have hsub : φ '' Ioi 0 ⊆ Ioi 0 := by rintro _ ⟨w, hw, rfl⟩; exact hφp w hw
  have k1 : ∫ v in φ '' Ioi 0, dens h (1 + h) y' v ≤ ∫ v in Ioi 0, dens h (1 + h) y' v :=
    setIntegral_mono_set (dens_integrable h h1 hy'.le).integrableOn (Eventually.of_forall fun v => dens_nonneg hh0 hh2 v)
      (Eventually.of_forall hsub)
  have hpt : ∀ w ∈ Ioi (0:ℝ), dens h (1 + h) y w ≤ r ^ 2 * (|r * w / φ w| • dens h (1 + h) y' (φ w)) := by
    intro w hw
    have hw : 0 < w := hw
    have p0 := hφp w hw
    have hD : 0 < (1 + h) ^ 2 + w ^ 2 := by positivity
    have a1 : (1 + h) ^ 2 + φ w ^ 2 = r * ((1 + h) ^ 2 + w ^ 2) := by rw [hφs w hw]; ring
    have a2 : 4 * y' / (r * ((1 + h) ^ 2 + w ^ 2)) = 4 * y / ((1 + h) ^ 2 + w ^ 2) := by rw [hyr]; field_simp
    rw [smul_eq_mul, abs_of_pos (by positivity), dens, dens, a1, a2]
    have he := (Real.exp_pos (-(4 * y / ((1 + h) ^ 2 + w ^ 2)))).le
    set e := Real.exp (-(4 * y / ((1 + h) ^ 2 + w ^ 2)))
    set D := (1 + h) ^ 2 + w ^ 2 with hDd
    have e3 : r ^ 2 * (r * w / φ w * (φ w * PP h (φ w) / (r * D) ^ 2 * e)) = (r * PP h (φ w)) * (w * (D ^ 2)⁻¹ * e) := by
      field_simp
    have e4 : w * PP h w / D ^ 2 * e = PP h w * (w * (D ^ 2)⁻¹ * e) := by field_simp
    rw [e3, e4]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    -- the main inequality
    have hb : 0 < 1 - h ^ 2 := by nlinarith
    rw [PP_eq hh0 hh2 hw.le, PP_eq hh0 hh2 p0.le]
    have hc := arctan_mul_le (k := r⁻¹) (by positivity) (inv_le_one_of_one_le₀ hr1)
      (t := r * (2 * h * φ w / (1 - h ^ 2 + φ w ^ 2))) (by positivity)
    rw [inv_mul_cancel_left₀ hr0.ne', inv_mul_le_iff₀ hr0] at hc
    refine (Real.arctan_strictMono.monotone ?_).trans hc
    have hs := hφw w hw
    have hq := hφs w hw
    set s := φ w
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    -- `w (w² + T²) / (b + w²)` increases
    have m1 : w * (w ^ 2 + (1 + h) ^ 2) * (1 - h ^ 2 + s ^ 2) ≤ s * (s ^ 2 + (1 + h) ^ 2) * (1 - h ^ 2 + w ^ 2) := by
      have : s * (s ^ 2 + (1 + h) ^ 2) * (1 - h ^ 2 + w ^ 2) - w * (w ^ 2 + (1 + h) ^ 2) * (1 - h ^ 2 + s ^ 2) =
          (s - w) * ((1 - h ^ 2) * (s ^ 2 + s * w + w ^ 2) + (1 + h) ^ 2 * (1 - h ^ 2) + s * w * (s * w) - (1 + h) ^ 2 * (s * w)) + 0 := by ring
      have h5 : 0 ≤ (s - w) * ((1 - h ^ 2) * (s ^ 2 + s * w + w ^ 2) + (1 + h) ^ 2 * (1 - h ^ 2) + s * w * (s * w) - (1 + h) ^ 2 * (s * w)) := by
        refine mul_nonneg (by linarith) ?_
        have h6 : (1 - h ^ 2) * (3 * (s * w)) ≤ (1 - h ^ 2) * (s ^ 2 + s * w + w ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (s - w)]) hb.le
        have h7 : 0 ≤ (1 + h) * (2 - 4 * h) * (s * w) := by
          have : 0 ≤ 2 - 4 * h := by linarith
          positivity
        have h8 : 0 ≤ (1 + h) ^ 2 * (1 - h ^ 2) := by positivity
        nlinarith [mul_self_nonneg (s * w)]
      linarith
    have m2 : r * (w ^ 2 + (1 + h) ^ 2) = s ^ 2 + (1 + h) ^ 2 := by rw [hq]; ring
    have m3 : 0 < w ^ 2 + (1 + h) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ m3
    calc _ = 2 * h * (w * (w ^ 2 + (1 + h) ^ 2) * (1 - h ^ 2 + s ^ 2)) := by ring
      _ ≤ 2 * h * (s * (s ^ 2 + (1 + h) ^ 2) * (1 - h ^ 2 + w ^ 2)) := by gcongr
      _ = _ := by rw [← m2]; ring
  have k2 : ∫ v in Ioi 0, dens h (1 + h) y v ≤ r ^ 2 * ∫ v in φ '' Ioi 0, dens h (1 + h) y' v := by
    rw [hcv, ← integral_const_mul]
    exact setIntegral_mono_on (dens_integrable h h1 hy.le).integrableOn
      ((hii.1 ((dens_integrable h h1 hy'.le).integrableOn)).const_mul _) measurableSet_Ioi hpt
  rw [gap_parts hh0 hh2 h1 hy.le, gap_parts hh0 hh2 h1 hy'.le, hev y hy.le, hev y' hy'.le]
  have k3 := k2.trans (mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ r ^ 2))
  have hp := Real.pi_pos
  calc _ = 8 * y ^ 2 / Real.pi * ∫ v in Ioi 0, dens h (1 + h) y v := by ring
    _ ≤ 8 * y ^ 2 / Real.pi * (r ^ 2 * ∫ v in Ioi 0, dens h (1 + h) y' v) := by gcongr
    _ = _ := by rw [hyr]; ring

end LittExact
