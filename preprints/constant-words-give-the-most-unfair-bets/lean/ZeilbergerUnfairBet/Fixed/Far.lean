import ZeilbergerUnfairBet.Threshold.Approx

/-!
# The characteristic function near the point 1, for words of any fixed length

`error_bound` asks for long words. Here the words are fixed and `τ` is large, so the constants depend on the pair.
-/

open Finset PowerSeries

namespace LittThreshold

set_option linter.unusedSectionVars false

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q}

theorem hp_mul_neg (τ : ℝ) : hp τ * hp (-τ) = ((‖hp τ‖ ^ 2 : ℝ) : ℂ) := by
  have : hp (-τ) = (starRingEnd ℂ) (hp τ) := by
    simp only [hp, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
    push_cast; ring
  rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `HS` less its leading term. -/
noncomputable def Rem (l : ℕ) (A B : ℕ → Fin q) (τ : ℝ) : PowerSeries ℂ :=
  C (hp τ) * ov l B B + C (hp (-τ)) * ov l A A + (ov l A A * ov l B B - ov l B A * ov l A B)

theorem HS_eq_Rem (τ : ℝ) : HS l A B τ = C ((‖hp τ‖ ^ 2 : ℝ) : ℂ) + Rem l A B τ := by
  rw [← hp_mul_neg, HS, Rem, map_mul]; ring

theorem Rem_W (τ : ℝ) : W (wt q) (Rem l A B τ) (6 * ‖hp τ‖ + 18) := by
  have hw := wt_nonneg (q := q)
  have hc2 : W (wt q) (C (hp (-τ))) ‖hp τ‖ := by rw [← norm_hp_neg]; exact W.C _
  refine ((((W.C _).mul hw (ov_W B B)).add hw (hc2.mul hw (ov_W A A))).add hw
    (((ov_W A A).mul hw (ov_W B B)).sub hw ((ov_W B A).mul hw (ov_W A B)))).mono ?_
  linarith

theorem HS_inv_far (hq : 2 ≤ q) {τ : ℝ} (hn : 15 ≤ ‖hp τ‖) : ∃ J : PowerSeries ℂ, J * HS l A B τ = 1 ∧
    W (wt q) J (2 / ‖hp τ‖ ^ 2) ∧ ‖hp τ‖ ^ 2 / 2 ≤ (ev (HS l A B τ)).re := by
  have hw := wt_nonneg (q := q)
  have hρ : 1 ≤ wt q := by linarith [one_le_wt hq]
  have hR := Rem_W (l := l) (A := A) (B := B) τ
  have hE := HS_eq_Rem (l := l) (A := A) (B := B) τ
  set n := ‖hp τ‖ with hnd
  have hn0 : 0 < n := by linarith
  have hc0 : ((n ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : n ^ 2 ≠ 0)
  have hci : ‖(((n ^ 2 : ℝ) : ℂ))⁻¹‖ = 1 / n ^ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
  set h : PowerSeries ℂ := C (((n ^ 2 : ℝ) : ℂ)⁻¹) * Rem l A B τ with hh
  have hhW : W (wt q) h (1 / 2) := by
    refine ((W.C _).mul hw hR).mono ?_
    rw [hci, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1 : constantCoeff (1 + h) ≠ 0 := by
    intro h0
    have h2 := hhW.coeff_le hw 0
    rw [pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply] at h2
    rw [map_add, map_one] at h0
    rw [show constantCoeff h = -1 by linear_combination h0, norm_neg, norm_one] at h2
    norm_num at h2
  have h3 : (1 + h) * (1 + h)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ h1
  have h4 : W (wt q) (1 + h)⁻¹ 2 := (W.inv' hw hhW (by norm_num) h3).mono (by norm_num)
  have h5 : HS l A B τ = C ((n ^ 2 : ℝ) : ℂ) * (1 + h) := by
    rw [hE, hh, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  refine ⟨C (((n ^ 2 : ℝ) : ℂ)⁻¹) * (1 + h)⁻¹, ?_, ?_, ?_⟩
  · have h6 : (C (((n ^ 2 : ℝ) : ℂ)⁻¹) * C ((n ^ 2 : ℝ) : ℂ) : PowerSeries ℂ) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    rw [h5]
    linear_combination ((1 + h) * (1 + h)⁻¹) * h6 + h3
  · refine ((W.C _).mul hw h4).mono (le_of_eq ?_)
    rw [hci]; ring
  · rw [hE, ev_add hρ (W.C _) hR, ev_C, Complex.add_re, Complex.ofReal_re]
    have h7 := (Complex.abs_re_le_norm _).trans (hR.norm_ev hρ)
    have h8 := (abs_le.1 h7).1
    nlinarith

/-- `error_bound` for a fixed pair and `τ` large. -/
theorem error_far (hq : 2 ≤ q) (hAB : ∃ i < l, A i ≠ B i) {E : ℝ} (hE0 : 0 < E) (hE : ev (ES l A B) = E) :
    ∃ n0 K : ℝ, 0 < K ∧ ∀ τ : ℝ, n0 ≤ ‖hp τ‖ →
      (∃ b M η R, 0 < b ∧ (1 + M) * η ≤ 1 / 2 ∧ Renewal b M η (KK l A B τ) R (chiS l A B (pt τ))) ∧ ∀ N : ℕ, 0 < N →
      ‖(chi l A B (pt τ) N - chi l A B (pt (-τ)) N) -
        (((1 + KK l A B τ)⁻¹) ^ (N + 1) - ((1 + KK l A B (-τ))⁻¹) ^ (N + 1))‖ ≤ K / (‖hp τ‖ * N) := by
  have hc := c0_pos (q := q) (l := l)
  set c := c0 q l with hcd
  have hw := wt_nonneg (q := q)
  have hρ2 := one_le_wt hq
  have hρ : 1 ≤ wt q := by linarith
  have hL : (0:ℝ) < l + 4 := by positivity
  have hc1 : c ≤ 1 := by
    have : (2:ℝ) ≤ q := by exact_mod_cast hq
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hE13 : E ≤ 13 := by
    have := (ES_W (l := l) (A := A) (B := B)).norm_ev hρ
    rwa [hE, Complex.norm_real, Real.norm_of_nonneg hE0.le] at this
  set M : ℝ := 751400 / E with hM
  have hM0 : 0 < M := by positivity
  set P : ℝ := 6 * (1 + M) * (c * (26 * (l + 4) * 2)) * (624 * 28900 / E) + 4 * (1 + M) * (c * (624 * (l + 4) * 2)) with hP
  have hP0 : 0 < P := by positivity
  refine ⟨15 + (l + 4) + 104 * (1 + M) * (l + 4), P * (28900 / (c * E)), by positivity, fun τ hτ => ?_⟩
  set n := ‖hp τ‖ with hnd
  have hbig : 0 < 104 * (1 + M) * (l + 4) := by positivity
  have hn15 : 15 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hn3 : (l:ℝ) + 4 ≤ n ^ 2 := by linarith
  have hn4 : 104 * (1 + M) * (l + 4) ≤ n ^ 2 := by linarith
  set b : ℝ := c * E / (28900 * n ^ 2) with hb
  have hb0 : 0 < b := by positivity
  have hbl : b * (l + 4) ≤ 1 / 2 := by
    rw [hb, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : c * E ≤ 13 := by nlinarith
    nlinarith [mul_le_mul this hn3 hL.le (by norm_num)]
  have hl0 : (0:ℝ) ≤ l := by positivity
  have hb4 : b ≤ 1 / 4 := by nlinarith
  have hω : (1:ℝ) ≤ 1 + b := by linarith
  have hω0 : (0:ℝ) ≤ 1 + b := by linarith
  have hωρ : 1 + b + 1 / 4 ≤ wt q := by linarith
  have hωl : (1 + b) ^ l ≤ 2 := by
    have h1 : (1 + b) ^ l ≤ Real.exp (b * l) := by
      rw [mul_comm, Real.exp_nat_mul]
      exact pow_le_pow_left₀ hω0 (by linarith [Real.add_one_le_exp b]) l
    have h2 : b * l ≤ 1 / 2 := by nlinarith
    have h3 : Real.exp (1 / 2) ≤ 2 := by
      have h4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
    exact h1.trans ((Real.exp_le_exp.2 h2).trans h3)
  have data : ∀ σ : ℝ, ‖hp σ‖ = n → ∃ J : PowerSeries ℂ, J * HS l A B σ = 1 ∧ W (wt q) J (2 / n ^ 2) ∧
      W (wt q) (ES l A B * J) (26 / n ^ 2) ∧ KK l A B σ = c * ev (ES l A B * J) ∧
      Renewal b M (c * (26 / n ^ 2 * (l + 4) * 2)) (KK l A B σ) (shiftTl c l (ES l A B * J))
        (chiS l A B (pt σ)) := by
    intro σ hσ
    obtain ⟨J, h1, h2, h3⟩ := HS_inv_far (l := l) (A := A) (B := B) hq (τ := σ) (by rw [hσ]; exact hn15)
    rw [hσ] at h2 h3
    have h4 : W (wt q) (ES l A B * J) (26 / n ^ 2) := (ES_W.mul hw h2).mono (le_of_eq (by ring))
    have hH := HS_W (l := l) (A := A) (B := B) σ
    rw [hσ] at hH
    have h5 : ev J * ev (HS l A B σ) = 1 := by rw [← ev_mul hρ h2 hH, h1, ev_one]
    have h6 : KK l A B σ = c * ev (ES l A B * J) := by
      have : ev (HS l A B σ) ≠ 0 := right_ne_zero_of_mul_eq_one h5
      rw [KK, ev_mul hρ ES_W h2]
      congr 1
      field_simp
      linear_combination (-ev (ES l A B)) * h5
    refine ⟨J, h1, h2, h4, h6, ?_, ?_, ?_, ?_⟩
    · have h7 : (KK l A B σ).re = c * (E * ((ev (HS l A B σ)).re / Complex.normSq (ev (HS l A B σ)))) := by
        rw [KK, hE, Complex.re_ofReal_mul, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
      have h8 : Complex.normSq (ev (HS l A B σ)) ≤ (85 * n ^ 2) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hH.norm_ev hρ) 2
      have h9 : 0 < Complex.normSq (ev (HS l A B σ)) := Complex.normSq_pos.2 (right_ne_zero_of_mul_eq_one h5)
      have h10 : 1 / (14450 * n ^ 2) ≤ (ev (HS l A B σ)).re / Complex.normSq (ev (HS l A B σ)) := by
        rw [div_le_div_iff₀ (by positivity) h9]
        nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 14450 * n ^ 2)]
      rw [h7, hb]
      calc 2 * (c * E / (28900 * n ^ 2)) = c * (E * (1 / (14450 * n ^ 2))) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    · rw [h6, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      refine (mul_le_mul_of_nonneg_left (h4.norm_ev hρ) hc.le).trans (le_of_eq ?_)
      rw [hb, hM]; field_simp; norm_num
    · refine (shiftTl_W hω hωρ h4 c l).mono ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
      gcongr
    · rw [h6, shiftTl_eq hρ h4]
      have h7 := HS_mul l A B hAB σ
      have h8 : (C (c : ℂ) : PowerSeries ℂ) = C ((q : ℂ)⁻¹ ^ l) := by rw [hcd, c0]; push_cast; rfl
      rw [h8]
      linear_combination J * h7 - ((1 - X) * chiS l A B (pt σ) - 1) * h1
  obtain ⟨J₁, a1, a2, a3, a4, a5⟩ := data τ rfl
  obtain ⟨J₂, b1, b2, b3, b4, b5⟩ := data (-τ) (norm_hp_neg τ)
  have hodd : W (wt q) (ES l A B * J₁ - ES l A B * J₂) (624 / n ^ 3) := by
    have e : ES l A B * J₁ - ES l A B * J₂ = ES l A B * (J₁ * J₂ * (HS l A B (-τ) - HS l A B τ)) := by
      linear_combination (ES l A B * J₂) * a1 - (ES l A B * J₁) * b1
    rw [e]
    refine (ES_W.mul hw ((a2.mul hw b2).mul hw (HS_odd τ))).mono (le_of_eq ?_)
    rw [← hnd]; field_simp; norm_num
  have hη : (1 + M) * (c * (26 / n ^ 2 * (l + 4) * 2)) ≤ 1 / 2 := by
    have e : (1 + M) * (c * (26 / n ^ 2 * (l + 4) * 2)) = c * (104 * (1 + M) * (l + 4)) / (2 * n ^ 2) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul hc1 hn4 hbig.le (by norm_num)]
  refine ⟨⟨b, M, _, _, hb0, hη, a5⟩, fun N hN => ?_⟩
  have hθ : W (1 + b) (shiftTl c l (ES l A B * J₁) - shiftTl c l (ES l A B * J₂))
      (c * (624 / n ^ 3 * (l + 4) * 2)) := by
    rw [shiftTl_sub hρ a3 b3]
    refine (shiftTl_W hω hωρ hodd c l).mono ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
    gcongr
  have hD : ‖KK l A B τ - KK l A B (-τ)‖ / b ≤ 624 * 28900 / E / n := by
    rw [a4, b4, ← mul_sub, ← ev_sub hρ a3 b3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
      div_le_iff₀ hb0]
    refine (mul_le_mul_of_nonneg_left (hodd.norm_ev hρ) hc.le).trans (le_of_eq ?_)
    rw [hb]; field_simp
  have main := renewal_odd hb0 a5 b5 hη hθ N
  simp only [chiS, coeff_mk] at main
  set Z := ‖(chi l A B (pt τ) N - chi l A B (pt (-τ)) N) -
      (((1 + KK l A B τ)⁻¹) ^ (N + 1) - ((1 + KK l A B (-τ))⁻¹) ^ (N + 1))‖
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : Z * (1 + b) ^ N ≤ P / n ^ 3 := by
    refine main.trans ?_
    calc _ ≤ 6 * (1 + M) * (c * (26 / n ^ 2 * (l + 4) * 2)) * (624 * 28900 / E / n) +
          4 * (1 + M) * (c * (624 / n ^ 3 * (l + 4) * 2)) := by gcongr
      _ = _ := by rw [hP]; field_simp
  have h2 : N * b ≤ (1 + b) ^ N := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ b by linarith) N
    linarith
  have h3 : Z * (N * b) ≤ P / n ^ 3 := (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h1
  rw [le_div_iff₀ (by positivity)]
  have h4 : Z * (n * N) = Z * (N * b) * (28900 * n ^ 3 / (c * E)) := by rw [hb]; field_simp
  rw [h4]
  calc _ ≤ P / n ^ 3 * (28900 * n ^ 3 / (c * E)) := by gcongr
    _ = P * (28900 / (c * E)) := by field_simp

end LittThreshold
