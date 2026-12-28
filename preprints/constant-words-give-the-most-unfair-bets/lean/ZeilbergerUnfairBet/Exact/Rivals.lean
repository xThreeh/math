import ZeilbergerUnfairBet.Exact.Ratio

/-!
# The functions of the rivals, against the function of the constant word
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

variable {g h T2 E x : ℝ}

theorem PP_ratio (hg0 : 0 < g) (hgh : g ≤ h) (hh1 : h < 1) {lam : ℝ} (hl : 0 < lam) (hl2 : lam ^ 2 * (1 - h ^ 2) ≤ 1 - g ^ 2)
    {w : ℝ} (hw : 0 ≤ w) : PP g (lam * w) ≤ (g / (h * lam) + g * h * lam / (3 * (1 - g ^ 2))) * PP h w := by
  have hh0 : 0 < h := by linarith
  have ha : 0 < 1 - g ^ 2 := by nlinarith
  have hb : 0 < 1 - h ^ 2 := by nlinarith
  rw [PP_eq hg0.le (by linarith) (by positivity), PP_eq hh0.le hh1 hw]
  set zg := 2 * g * (lam * w) / (1 - g ^ 2 + (lam * w) ^ 2) with hzg
  set zh := 2 * h * w / (1 - h ^ 2 + w ^ 2) with hzh
  set κ := g / (h * lam) with hκ
  have hκ0 : 0 < κ := by positivity
  have hzg0 : 0 ≤ zg := by positivity
  have h1 : zg ≤ κ * zh := by
    rw [hzg, hzh, hκ, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ 2 * g * w * h * ((1 - g ^ 2) - lam ^ 2 * (1 - h ^ 2)) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h2 : zg ^ 2 ≤ g ^ 2 / (1 - g ^ 2) := by
    rw [hzg, div_pow, div_le_div_iff₀ (by positivity) ha]
    have : 0 ≤ g ^ 2 * (1 - g ^ 2 - (lam * w) ^ 2) ^ 2 := by positivity
    nlinarith
  set t := zg / κ with ht
  have ht0 : 0 ≤ t := by positivity
  have hzt : zg = κ * t := by rw [ht]; field_simp
  have h3 : t ≤ zh := by rw [ht, div_le_iff₀ hκ0]; linarith
  have h4 := (le_arctan ht0).trans (Real.arctan_strictMono.monotone h3)
  have h5 : κ * (1 + t ^ 2 / 3) ≤ κ + g * h * lam / (3 * (1 - g ^ 2)) := by
    have e1 : κ * (1 + t ^ 2 / 3) = κ + zg ^ 2 / (3 * κ) := by rw [hzt]; field_simp
    have e2 : g ^ 2 / (1 - g ^ 2) / (3 * κ) = g * h * lam / (3 * (1 - g ^ 2)) := by rw [hκ]; field_simp
    rw [e1, ← e2]; gcongr
  have h6 : 0 ≤ Real.arctan zh := Real.arctan_nonneg.2 (ht0.trans h3)
  calc _ ≤ zg := arctan_le hzg0
    _ = κ * (1 + t ^ 2 / 3) * (t / (1 + t ^ 2 / 3)) := by rw [hzt]; field_simp
    _ ≤ κ * (1 + t ^ 2 / 3) * Real.arctan zh := by gcongr
    _ ≤ _ := by gcongr

/-- The ratio against a constant word when the other word has the overlaps `U`. -/
theorem PP_const {U : ℝ} (hU : 0 ≤ U) (hUh : U ≤ h) (hh0 : 0 < h) (hh1 : h < 1) {lam : ℝ} (hl : 1 ≤ lam) (hl2 : lam ≤ 1 + U / (1 + h))
    {w : ℝ} (hw : 0 ≤ w) : PP (h - U) (lam * w) ≤ (1 - U * h / (1 + h) * (1 - U / 2)) * PP h w := by
  rcases hw.eq_or_lt with rfl | hw
  · simp [PP]
  set g := h - U with hg
  have hg0 : 0 ≤ g := by linarith
  have hgh : g ≤ h := by linarith
  have hb : 0 < 1 - h ^ 2 := by nlinarith
  have ha : 1 - h ^ 2 ≤ 1 - g ^ 2 := by nlinarith
  set k := U * h / (1 + h) * (1 - U / 2) with hk
  have hk0 : 0 ≤ k := mul_nonneg (by positivity) (by linarith)
  have hk1 : k ≤ U * h / (1 + h) := by
    have : 0 ≤ U * h / (1 + h) := by positivity
    rw [hk]; nlinarith
  have hUh2 : U * h / (1 + h) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hk2 : k * h ≤ U / (1 + h) := by
    calc k * h ≤ U * h / (1 + h) * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr; nlinarith
  have hkey : g * lam ≤ h * (1 - k) := by
    calc g * lam ≤ g * (1 + U / (1 + h)) := by gcongr
      _ = h - U / (1 + h) - U ^ 2 / (1 + h) := by rw [hg]; field_simp; ring
      _ ≤ h * (1 - k) := by
        have : 0 ≤ U ^ 2 / (1 + h) := by positivity
        linarith
  have hgl : 0 ≤ g * lam := by positivity
  rw [PP_eq hg0 (by linarith) (by positivity), PP_eq hh0.le hh1 hw.le]
  set zg := 2 * g * (lam * w) / (1 - g ^ 2 + (lam * w) ^ 2) with hzg
  set zh := 2 * h * w / (1 - h ^ 2 + w ^ 2) with hzh
  have ha0 : 0 < 1 - g ^ 2 := by linarith
  have hzg0 : 0 ≤ zg := by positivity
  have hzh0 : 0 < zh := by positivity
  have hmain : zg * (1 + k * zh ^ 2) ≤ (1 - k) * zh := by
    have c0 : g * lam * (1 - h ^ 2) ≤ h * (1 - k) * (1 - g ^ 2) := mul_le_mul hkey ha hb.le (hgl.trans hkey)
    have c2 : g * lam ≤ h * (1 - k) * lam ^ 2 := hkey.trans (le_mul_of_one_le_right (hgl.trans hkey) (one_le_pow₀ hl))
    have c1 : g * lam * (2 * (1 - h ^ 2) + 4 * k * h ^ 2) ≤ h * (1 - k) * (1 - g ^ 2 + lam ^ 2 * (1 - h ^ 2)) := by
      have d1 : 2 * (1 - h ^ 2) + 4 * k * h ^ 2 ≤ 1 - g ^ 2 + lam ^ 2 * (1 - h ^ 2) := by
        have d2 : 1 * (1 - h ^ 2) ≤ lam ^ 2 * (1 - h ^ 2) := by gcongr; exact one_le_pow₀ hl
        have d3 : 4 * k * h ^ 2 ≤ 2 * h * U - U ^ 2 := by
          have d4 : 4 * k * h ^ 2 = U * (2 - U) * (2 * h ^ 3 / (1 + h)) := by rw [hk]; field_simp; ring
          have d5 : 2 * h ^ 3 / (1 + h) ≤ h ^ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg (sq_nonneg h) (by linarith : 0 ≤ 1 - h)]
          have d6 : U * (2 - U) * (2 * h ^ 3 / (1 + h)) ≤ U * (2 - U) * h ^ 2 := by
            have : 0 ≤ U * (2 - U) := mul_nonneg hU (by linarith)
            gcongr
          have d7 : 0 ≤ U * ((1 - h) * (2 * h - U * (1 + h))) := by
            refine mul_nonneg hU (mul_nonneg (by linarith) ?_)
            nlinarith
          rw [d4]; nlinarith
        have d8 : 1 - g ^ 2 = 1 - h ^ 2 + (2 * h * U - U ^ 2) := by rw [hg]; ring
        linarith
      exact mul_le_mul hkey d1 (by positivity) (hgl.trans hkey)
    have hpoly : g * lam * ((1 - h ^ 2 + w ^ 2) ^ 2 + 4 * k * h ^ 2 * w ^ 2) ≤ h * (1 - k) * ((1 - h ^ 2 + w ^ 2) * (1 - g ^ 2 + (lam * w) ^ 2)) := by
      have e0 := mul_le_mul_of_nonneg_right c0 hb.le
      have e1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg w)
      have e2 := mul_le_mul_of_nonneg_right c2 (sq_nonneg (w ^ 2))
      nlinarith
    have hA : 0 < 1 - g ^ 2 + (lam * w) ^ 2 := by positivity
    have hB : 0 < 1 - h ^ 2 + w ^ 2 := by positivity
    have e3 : zg * (1 + k * zh ^ 2) = 2 * w * (g * lam * ((1 - h ^ 2 + w ^ 2) ^ 2 + 4 * k * h ^ 2 * w ^ 2)) *
        ((1 - g ^ 2 + (lam * w) ^ 2) * (1 - h ^ 2 + w ^ 2) ^ 2)⁻¹ := by
      rw [hzg, hzh]; field_simp; ring
    have e4 : (1 - k) * zh = 2 * w * (h * (1 - k) * ((1 - h ^ 2 + w ^ 2) * (1 - g ^ 2 + (lam * w) ^ 2))) *
        ((1 - g ^ 2 + (lam * w) ^ 2) * (1 - h ^ 2 + w ^ 2) ^ 2)⁻¹ := by
      rw [hzh]; field_simp
    rw [e3, e4]
    gcongr
  have hc := arctan_mul_le hk0 (by linarith) hzh0.le
  have hz1 : 0 ≤ k * zh := by positivity
  have hp : zg * (k * zh) < 1 := by
    by_contra hcon
    push Not at hcon
    have h7 := mul_le_mul_of_nonneg_right hcon hzh0.le
    have h8 : 0 ≤ k * zh := hz1
    have h9 : zg = 0 := by nlinarith
    rw [h9] at hcon; norm_num at hcon
  have hadd := Real.arctan_add hp
  have hle : Real.arctan ((zg + k * zh) / (1 - zg * (k * zh))) ≤ Real.arctan zh := by
    refine Real.arctan_strictMono.monotone ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

/-- A bet against a constant word. -/
theorem gap_const {U : ℝ} (hU : 0 ≤ U) (hUh : U ≤ h) (hh0 : 0 < h) (hh1 : h < 1) (hT1 : (1 + h) ^ 2 ≤ T2) (hT2 : T2 ≤ (1 + h + U) ^ 2)
    (hE : 0 ≤ E) (hx : 0 ≤ x) :
    gap (h - U) (Real.sqrt T2) (x * E) ≤ (1 - U * h / (1 + h) * (1 - U / 2)) * gap h (1 + h) (x * ((1 + h) ^ 2 * E / T2)) := by
  have h1 : 0 < 1 + h := by linarith
  refine gap_scale (by linarith) (by linarith) hh0.le hh1 (lt_of_lt_of_le (by positivity) hT1) hE hx fun w hw =>
    PP_const hU hUh hh0 hh1 ?_ ?_ hw
  · rw [one_le_div h1]; exact Real.le_sqrt_of_sq_le hT1
  · rw [div_le_iff₀ h1]
    have : Real.sqrt T2 ≤ 1 + h + U := Real.sqrt_le_iff.2 ⟨by linarith, hT2⟩
    refine this.trans (le_of_eq ?_)
    field_simp

/-- A bet without a constant word. -/
theorem gap_gen (hg0 : 0 < g) (hgh : g ≤ h) (hh1 : h < 1) (hT : 0 < T2) (hT2 : T2 ≤ (1 + h) ^ 2) (hE : 0 ≤ E) (hx : 0 ≤ x) :
    gap g (Real.sqrt T2) (x * E) ≤ (g * (1 + h) / (h * Real.sqrt T2) + g * h * Real.sqrt T2 / (3 * (1 + h) * (1 - g ^ 2))) *
      gap h (1 + h) (x * ((1 + h) ^ 2 * E / T2)) := by
  have hh0 : 0 < h := by linarith
  have h1 : 0 < 1 + h := by linarith
  have hs0 : 0 < Real.sqrt T2 := Real.sqrt_pos.2 hT
  have ha : 0 < 1 - g ^ 2 := by nlinarith
  refine gap_scale hg0.le (by linarith) hh0.le hh1 hT hE hx fun w hw => ?_
  have hl1 : Real.sqrt T2 / (1 + h) ≤ 1 := by
    rw [div_le_one h1]; exact Real.sqrt_le_iff.2 ⟨h1.le, hT2⟩
  refine (PP_ratio hg0 hgh hh1 (lam := Real.sqrt T2 / (1 + h)) (by positivity) ?_ hw).trans (le_of_eq ?_)
  · have : (Real.sqrt T2 / (1 + h)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hl1
    have hb : 0 < 1 - h ^ 2 := by nlinarith
    nlinarith
  · field_simp

end LittExact
