import ZeilbergerUnfairBet.Threshold.Rival
import ZeilbergerUnfairBet.Threshold.Unimodal

/-!
# A common margin
-/

open MeasureTheory Set Filter Topology

namespace LittThreshold

/-- Lower bound of the order of `1 / √x`. -/
theorem gap_lower {h0 x0 : ℝ} (hh0 : 0 < h0) (hx0 : 0 < x0) :
    ∃ κ, 0 < κ ∧ ∀ h, h0 ≤ h → h < 1 → ∀ x, x0 ≤ x → κ / Real.sqrt x ≤ gap h (1 + h) x := by
  set r := x0 / (4 / 3 + x0) with hr
  have hr0 : 0 < r := by positivity
  set m := 2 * h0 * r / (4 / x0 + 4) ^ 2 * Real.exp (-4) with hm
  have hm0 : 0 < m := by positivity
  refine ⟨4 / Real.pi * m, by positivity, fun h h1 h2 x hx => ?_⟩
  have hx' : 0 < x := by linarith
  have hpi := Real.pi_pos
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx'
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx'.le
  have hh : 0 < h := by linarith
  rw [gap_parts hh.le h2 (by linarith) hx'.le]
  have hi := dens_integrable h (T := 1 + h) (y := x) (by linarith) hx'.le
  have key : Real.sqrt x * (m / x ^ 2) ≤ ∫ v, dens h (1 + h) x v := by
    have e1 : ∫ v in Icc (Real.sqrt x) (2 * Real.sqrt x), m / x ^ 2 = Real.sqrt x * (m / x ^ 2) := by
      rw [setIntegral_const, smul_eq_mul]
      congr 1
      rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    rw [← e1]
    refine le_trans ?_ (setIntegral_le_integral hi (Eventually.of_forall fun v => dens_nonneg hh.le h2 v) (s := Icc (Real.sqrt x) (2 * Real.sqrt x)))
    refine setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc fun w hw => ?_
    have hw0 : 0 < w := lt_of_lt_of_le hs hw.1
    have z1 : x ≤ w ^ 2 := by rw [← hs2]; exact pow_le_pow_left₀ hs.le hw.1 2
    have z2 : w ^ 2 ≤ 4 * x := by
      have := pow_le_pow_left₀ hw0.le hw.2 2
      rw [mul_pow, hs2] at this; linarith
    have hP := le_PP hh.le h2 w
    have hP2 : 2 * h0 * r ≤ w * PP h w := by
      refine le_trans ?_ hP
      have h3 : r ≤ w ^ 2 / (1 + h ^ 2 / 3 + w ^ 2) := by
        rw [hr, div_le_div_iff₀ (by positivity) (by positivity)]
        have : h ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_pos hx0 hx0]
      calc _ ≤ 2 * h * (w ^ 2 / (1 + h ^ 2 / 3 + w ^ 2)) := by gcongr
        _ = _ := by ring
    have hA : (1 + h) ^ 2 + w ^ 2 ≤ (4 / x0 + 4) * x := by
      have h3 : 4 ≤ 4 / x0 * x := by rw [div_mul_eq_mul_div, le_div_iff₀ hx0]; linarith
      have h4 : (1 + h) ^ 2 ≤ 4 := by nlinarith
      nlinarith
    have hE : Real.exp (-4) ≤ Real.exp (-(4 * x / ((1 + h) ^ 2 + w ^ 2))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1 + h)]
    have hP3 : 0 ≤ w * PP h w := v_PP_nonneg hh.le h2 w
    calc m / x ^ 2 = 2 * h0 * r / ((4 / x0 + 4) * x) ^ 2 * Real.exp (-4) := by rw [hm]; field_simp
      _ ≤ _ := by unfold dens; gcongr
  calc _ = 4 * x / Real.pi * (Real.sqrt x * (m / x ^ 2)) := by
        have : x ^ 2 = Real.sqrt x ^ 2 * x := by rw [hs2]; ring
        rw [this]; field_simp
    _ ≤ _ := by gcongr

theorem exp_small {b x : ℝ} (hb : 0 < b) (hx : 0 < x) : Real.exp (-(4 * x / b)) / b ^ 2 ≤ b ^ 2 / x ^ 4 := by
  have hu : 0 < 4 * x / b := by positivity
  have h := Real.pow_div_factorial_le_exp _ hu.le 4
  rw [Real.exp_neg, inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have e : (4 * x / b) ^ 4 / (Nat.factorial 4 : ℝ) = 32 / 3 * (x ^ 4 / b ^ 4) := by
    simp [Nat.factorial]; field_simp; norm_num
  rw [e] at h
  have h2 : x ^ 4 / b ^ 4 ≤ Real.exp (4 * x / b) := by
    refine le_trans ?_ h
    have : 0 ≤ x ^ 4 / b ^ 4 := by positivity
    linarith
  rw [div_le_iff₀ (by positivity)] at h2
  calc _ ≤ _ := h2
    _ = _ := by ring

theorem weight_le {h E : ℝ} (hh : 0 < h) (h2 : h < 1) (hE0 : 0 < E) (w : ℝ) :
    Real.sqrt E * (2 * h * w ^ 2 / (1 - h ^ 2 + E * w ^ 2)) ≤ 2 * h / Real.sqrt E := by
  have hsE0 := Real.sqrt_pos.2 hE0
  have hsE2 : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE0.le
  have hk1 : 0 < 1 - h ^ 2 := by nlinarith
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hsE0]
  have : Real.sqrt E * (2 * h * w ^ 2) * Real.sqrt E = 2 * h * (Real.sqrt E ^ 2 * w ^ 2) := by ring
  rw [this, hsE2]
  have : 0 ≤ 2 * h * (1 - h ^ 2) := by positivity
  linarith

theorem alg_far {h s d z : ℝ} (hs : s ≠ 0) (hd : 1 + d ≠ 0) (hz : z ≠ 0) :
    2 * h / s / z ^ 2 = (1 + d) ^ 3 / s * (2 * h * z / ((1 + d) * z) / ((1 + d) * z) ^ 2) := by
  field_simp

theorem pt_far {h x E s δ θ w : ℝ} (hh : 0 < h) (h2 : h < 1) (hx : 0 < x) (hE1 : 1 ≤ E) (hs : 0 < s) (hsE : s ≤ Real.sqrt E)
    (hδ : 0 < δ) (hcube : (1 + δ) ^ 3 / s ≤ θ) (h4z : 4 ≤ δ * w ^ 2) :
    rdens h ((1 + h) ^ 2) E x w ≤ θ * dens h (1 + h) x w := by
  have hw0 : 0 < w ^ 2 := by by_contra h'; have : δ * w ^ 2 ≤ 0 := by nlinarith
                             linarith
  have hq := weight_le hh h2 (by linarith : 0 < E) w
  have hP := le_PP hh.le h2 w
  have hal : (0:ℝ) < (1 + h) ^ 2 := by positivity
  have haE : (1 + h) ^ 2 / E ≤ (1 + h) ^ 2 := div_le_self hal.le hE1
  have haE0 : 0 < (1 + h) ^ 2 / E := by positivity
  have hsE0 : 0 < Real.sqrt E := by linarith
  have hh2 : h ^ 2 ≤ 1 := by nlinarith
  have hθ : 0 < θ := lt_of_lt_of_le (by positivity) hcube
  unfold rdens dens
  set z := w ^ 2 with hzd
  have h3 : Real.exp (-(4 * x / ((1 + h) ^ 2 / E + z))) ≤ Real.exp (-(4 * x / ((1 + h) ^ 2 + z))) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))
  have h5 : 1 + h ^ 2 / 3 + z ≤ (1 + δ) * z := by nlinarith
  have h6 : (1 + h) ^ 2 + z ≤ (1 + δ) * z := by nlinarith
  have h9 : z ^ 2 ≤ ((1 + h) ^ 2 / E + z) ^ 2 := pow_le_pow_left₀ hw0.le (by linarith) 2
  set X := Real.exp (-(4 * x / ((1 + h) ^ 2 + z)))
  have hX : 0 < X := Real.exp_pos _
  set A := (1 + h) ^ 2 + z
  have hA : 0 < A := by positivity
  set Y := (1 + h) ^ 2 / E + z
  have hY : 0 < Y := by positivity
  set N := 1 + h ^ 2 / 3 + z
  have hN : 0 < N := by positivity
  have h8 : 2 * h * z / ((1 + δ) * z) / ((1 + δ) * z) ^ 2 ≤ 2 * h * z / N / A ^ 2 := by gcongr
  have h7 : 2 * h / Real.sqrt E / z ^ 2 ≤ θ * (2 * h * z / N / A ^ 2) := by
    calc _ ≤ 2 * h / s / z ^ 2 := by gcongr
      _ = _ := alg_far hs.ne' (by positivity) hw0.ne' (d := δ)
      _ ≤ _ := mul_le_mul hcube h8 (by positivity) hθ.le
  calc _ ≤ 2 * h / Real.sqrt E / Y ^ 2 * X := by gcongr
    _ ≤ 2 * h / Real.sqrt E / z ^ 2 * X := by gcongr
    _ ≤ θ * (2 * h * z / N / A ^ 2) * X := by gcongr
    _ ≤ θ * (w * PP h w / A ^ 2) * X := by gcongr
    _ = _ := by ring

theorem tail_num {κ K C x : ℝ} (hκ : 0 < κ) (hK : 0 < K) (hx1 : 1 ≤ x) (hx2 : 8 * C / (Real.pi * κ * K) ≤ x) :
    4 * x / Real.pi * (C / x ^ 4) ≤ K / 2 * (κ / Real.sqrt x) := by
  have hpi := Real.pi_pos
  have hx' : 0 < x := by linarith
  have h8 : Real.sqrt x ≤ x := by
    have h1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.2 hx1
    have h2 := Real.sq_sqrt hx'.le
    nlinarith
  have h9 : κ / x ≤ κ / Real.sqrt x := by have := Real.sqrt_pos.2 hx'; gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h9 (by linarith))
  rw [div_le_iff₀ (by positivity)] at hx2
  have h11 : 0 < Real.pi * κ * K := by positivity
  have h10 : x * (Real.pi * κ * K) ≤ x * x * (Real.pi * κ * K) := by
    refine mul_le_mul_of_nonneg_right ?_ h11.le
    exact le_mul_of_one_le_left hx'.le hx1
  have e : 4 * x / Real.pi * (C / x ^ 4) = 8 * C / (2 * Real.pi * x ^ 2) / x := by field_simp; ring
  have e2 : K / 2 * (κ / x) = K / 2 * κ / x := by ring
  rw [e, e2]
  refine div_le_div_of_nonneg_right ?_ hx'.le
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- For long times the function decreases by a factor. -/
theorem gap_tail {h0 c : ℝ} (hh0 : 0 < h0) (hc : 1 < c) :
    ∃ X θ, 0 < X ∧ 0 < θ ∧ θ < 1 ∧ ∀ h, h0 ≤ h → h < 1 → ∀ x, X ≤ x → ∀ E, c ≤ E →
      gap h (1 + h) (x * E) ≤ θ * gap h (1 + h) x := by
  obtain ⟨κ, hκ, hlow⟩ := gap_lower hh0 one_pos
  set s := Real.sqrt c with hs
  have hs1 : 1 < s := by rw [hs, Real.lt_sqrt (by norm_num)]; linarith
  set δ := min 1 ((s - 1) / 14) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ (s - 1) / 14 := min_le_right _ _
  set Z := 4 / δ with hZ
  have hZ0 : 0 < Z := by positivity
  set θ1 := (s + 1) / (2 * s) with hθ1
  have hθ10 : 0 < θ1 := by positivity
  have hθ11 : θ1 < 1 := by rw [hθ1, div_lt_one (by positivity)]; linarith
  have hcube : (1 + δ) ^ 3 / s ≤ θ1 := by
    rw [hθ1, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 + δ) ^ 3 ≤ 1 + 7 * δ := by nlinarith [mul_pos hδ0 hδ0]
    nlinarith
  set C := 2 * Real.sqrt Z * (2 * (4 + Z) ^ 2) with hC
  have hC0 : 0 < C := by have := Real.sqrt_pos.2 hZ0; positivity
  have hpi := Real.pi_pos
  set X := max 1 (8 * C / (Real.pi * κ * (1 - θ1))) with hX
  have h1θ : 0 < 1 - θ1 := by linarith
  refine ⟨X, (1 + θ1) / 2, lt_of_lt_of_le one_pos (le_max_left _ _), by positivity, by linarith, fun h h1 h2 x hx E hE => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 8 * C / (Real.pi * κ * (1 - θ1)) ≤ x := (le_max_right _ _).trans hx
  have hx' : 0 < x := by linarith
  have hh : 0 < h := by linarith
  have hE0 : 0 < E := by linarith
  have hE1 : 1 ≤ E := by linarith
  have hsE : s ≤ Real.sqrt E := Real.sqrt_le_sqrt hE
  have hsE0 : 0 < Real.sqrt E := by linarith
  have hsE2 : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE0.le
  have hal : (0:ℝ) < (1 + h) ^ 2 := by positivity
  have hal4 : (1 + h) ^ 2 ≤ 4 := by nlinarith
  obtain ⟨hi, hb⟩ := rdens_bound hh.le h2 hal hE0 hx'.le
  rw [Real.sqrt_sq (by linarith)] at hb
  have hdi := dens_integrable h (T := 1 + h) (y := x) (by linarith) hx'.le
  set S := Icc (-Real.sqrt Z) (Real.sqrt Z) with hS
  have hSi : Integrable (S.indicator fun _ => 2 * (4 + Z) ^ 2 / x ^ 4) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hk1 : 0 < 1 - h ^ 2 := by nlinarith
  have pt : ∀ w, rdens h ((1 + h) ^ 2) E x w ≤ θ1 * dens h (1 + h) x w + S.indicator (fun _ => 2 * (4 + Z) ^ 2 / x ^ 4) w := by
    intro w
    have hz : 0 ≤ w ^ 2 := sq_nonneg w
    have hq := weight_le hh h2 hE0 w
    have haE : (1 + h) ^ 2 / E ≤ (1 + h) ^ 2 := div_le_self hal.le hE1
    have haE0 : 0 < (1 + h) ^ 2 / E := by positivity
    unfold rdens
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      have hd := dens_nonneg (T := 1 + h) (y := x) hh.le h2 w
      have hw2 : w ^ 2 ≤ Z := by
        have := sq_le_sq' hw.1 hw.2
        rwa [Real.sq_sqrt hZ0.le] at this
      have h3 := exp_small (b := (1 + h) ^ 2 / E + w ^ 2) (by positivity) hx'
      have h4 : 2 * h / Real.sqrt E ≤ 2 := by rw [div_le_iff₀ hsE0]; nlinarith
      have h5 : 0 ≤ θ1 * dens h (1 + h) x w := by positivity
      calc _ = Real.sqrt E * (2 * h * w ^ 2 / (1 - h ^ 2 + E * w ^ 2)) *
            (Real.exp (-(4 * x / ((1 + h) ^ 2 / E + w ^ 2))) / ((1 + h) ^ 2 / E + w ^ 2) ^ 2) := by ring
        _ ≤ 2 * (((1 + h) ^ 2 / E + w ^ 2) ^ 2 / x ^ 4) := mul_le_mul (hq.trans h4) h3 (by positivity) (by norm_num)
        _ ≤ 2 * ((4 + Z) ^ 2 / x ^ 4) := by gcongr; linarith
        _ = 2 * (4 + Z) ^ 2 / x ^ 4 := by ring
        _ ≤ _ := by linarith
    · rw [indicator_of_notMem hw, add_zero]
      have hw2 : Z ≤ w ^ 2 := by
        by_contra h'
        push Not at h'
        exact hw (abs_le.1 (Real.abs_le_sqrt h'.le))
      refine pt_far hh h2 hx' hE1 (by linarith) hsE hδ0 hcube ?_
      have : δ * Z = 4 := by rw [hZ]; field_simp
      rw [← this]; gcongr
  have h3 := integral_mono hi ((hdi.const_mul θ1).add hSi) pt
  have h4 : ∫ w, (θ1 * dens h (1 + h) x w + S.indicator (fun _ => 2 * (4 + Z) ^ 2 / x ^ 4) w) =
      θ1 * (∫ w, dens h (1 + h) x w) + C / x ^ 4 := by
    rw [integral_add (hdi.const_mul θ1) hSi, integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
    congr 1
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by have := Real.sqrt_nonneg Z; linarith), hC]; ring
  have h5 := gap_parts hh.le h2 (T := 1 + h) (y := x) (by linarith) hx'.le
  have h6 := hlow h h1 h2 x hx1
  have h7 : 4 * x / Real.pi * (C / x ^ 4) ≤ (1 - θ1) / 2 * (κ / Real.sqrt x) := by
    exact tail_num hκ h1θ hx1 hx2
  calc _ ≤ 4 * x / Real.pi * (θ1 * (∫ w, dens h (1 + h) x w) + C / x ^ 4) := by
        refine hb.trans (mul_le_mul_of_nonneg_left (h3.trans h4.le) (by positivity))
    _ = θ1 * gap h (1 + h) x + 4 * x / Real.pi * (C / x ^ 4) := by rw [h5]; ring
    _ ≤ θ1 * gap h (1 + h) x + (1 - θ1) / 2 * (κ / Real.sqrt x) := by linarith
    _ ≤ θ1 * gap h (1 + h) x + (1 - θ1) / 2 * gap h (1 + h) x := by gcongr
    _ = _ := by ring

theorem gap_continuousAt {h y : ℝ} (hh : -1 < h) (hy : 0 < y) :
    ContinuousAt (fun p : ℝ × ℝ => gap p.1 (1 + p.1) p.2) (h, y) := by
  unfold gap
  refine continuousAt_const.mul ?_
  have ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (h, y), -1 < p.1 ∧ 0 < p.2 :=
    (continuousAt_fst.eventually (lt_mem_nhds hh)).and (continuousAt_snd.eventually (lt_mem_nhds hy))
  refine continuousAt_of_dominated (bound := fun _ => 2) (Eventually.of_forall fun p => (by fun_prop : Measurable _).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [ev] with p hp
    refine Eventually.of_forall fun s => ?_
    have : ∀ b : ℝ, |Real.exp (-(p.2 * (4 / ((1 + p.1) ^ 2 + b ^ 2 * s ^ 2))))| ≤ 1 := fun b => by
      rw [Real.abs_exp]
      refine Real.exp_le_one_iff.2 ?_
      have : 0 ≤ p.2 * (4 / ((1 + p.1) ^ 2 + b ^ 2 * s ^ 2)) := mul_nonneg hp.2.le (by positivity)
      linarith
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [this (1 + p.1), this (1 - p.1)])
  · refine Eventually.of_forall fun s => ?_
    have h1 : 0 < 1 + h := by linarith
    have : ∀ b : ℝ → ℝ, Continuous b → ContinuousAt (fun p : ℝ × ℝ => Real.exp (-(p.2 * (4 / ((1 + p.1) ^ 2 + b p.1 ^ 2 * s ^ 2))))) (h, y) := by
      intro b hb
      have hc : Continuous fun p : ℝ × ℝ => (1 + p.1) ^ 2 + b p.1 ^ 2 * s ^ 2 := by fun_prop
      have hne : (1 + (h, y).1) ^ 2 + b (h, y).1 ^ 2 * s ^ 2 ≠ 0 := by simp only; positivity
      refine Real.continuous_exp.continuousAt.comp ?_
      exact ContinuousAt.neg (continuousAt_snd.mul (ContinuousAt.div continuousAt_const hc.continuousAt hne))
    exact (this (fun g => 1 + g) (by fun_prop)).sub (this (fun g => 1 - g) (by fun_prop))

end LittThreshold
