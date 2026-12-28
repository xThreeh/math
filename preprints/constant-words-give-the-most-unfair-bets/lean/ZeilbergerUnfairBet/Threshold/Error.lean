import ZeilbergerUnfairBet.Threshold.Shape
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The characteristic function against its main term, uniformly in the words
-/

open Finset PowerSeries

namespace LittThreshold

set_option linter.unusedSectionVars false

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q}

/-- `q ^ (-l)`. -/
noncomputable def c0 (q l : ℕ) : ℝ := ((q : ℝ)⁻¹) ^ l

/-- The word length is large enough for the estimates. -/
def Large (q l : ℕ) : Prop := 5096 * (4 * (3 / 4 : ℝ) ^ (l / 6 + 1)) ≤ 1 ∧ c0 q l * (l + 4) * 10 ^ 13 ≤ 1

theorem c0_pos : 0 < c0 q l := by
  have : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  unfold c0; positivity

/-- The main exponent. -/
noncomputable def KK (l : ℕ) (A B : ℕ → Fin q) (τ : ℝ) : ℂ := c0 q l * (ev (ES l A B) / ev (HS l A B τ))

theorem ov_W (u v : ℕ → Fin q) : W (wt q) (ov l u v) 3 := by rw [ov_eq]; exact setS_W (by simp)

theorem ES_W : W (wt q) (ES l A B) 13 := by
  have hw := wt_nonneg (q := q)
  exact (((((W.one).add hw (ov_W A A)).add hw (ov_W B B)).sub hw (ov_W B A)).sub hw (ov_W A B)).mono (by norm_num)

theorem HS_W (τ : ℝ) : W (wt q) (HS l A B τ) (85 * ‖hp τ‖ ^ 2) := by
  have hw := wt_nonneg (q := q)
  have hn := half_le_norm_hp τ
  have hc2 : W (wt q) (C (hp (-τ))) ‖hp τ‖ := by rw [← norm_hp_neg]; exact W.C _
  refine ((((W.C _).add hw (ov_W A A)).mul hw (hc2.add hw (ov_W B B))).sub hw ((ov_W B A).mul hw (ov_W A B))).mono ?_
  nlinarith

theorem abs_le_hp (τ : ℝ) : |τ| ≤ ‖hp τ‖ := by
  have := Complex.abs_im_le_norm (hp τ)
  simpa [hp] using this

theorem HS_odd (τ : ℝ) : W (wt q) (HS l A B (-τ) - HS l A B τ) (12 * ‖hp τ‖) := by
  have hw := wt_nonneg (q := q)
  have e : HS l A B (-τ) - HS l A B τ = C (hp (-τ) - hp τ) * (ov l B B - ov l A A) := by
    simp only [HS, neg_neg, map_sub]; ring
  rw [e]
  refine ((W.C _).mul hw ((ov_W B B).sub hw (ov_W A A))).mono ?_
  have : ‖hp (-τ) - hp τ‖ ≤ ‖hp τ‖ + ‖hp τ‖ := (norm_sub_le _ _).trans (by rw [norm_hp_neg])
  nlinarith

theorem error_bound (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i)
    (hE : ∃ x : ℝ, 1 / 4 ≤ x ∧ ev (ES l A B) = x) (τ : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(chi l A B (pt τ) N - chi l A B (pt (-τ)) N) -
      (((1 + KK l A B τ)⁻¹) ^ (N + 1) - ((1 + KK l A B (-τ))⁻¹) ^ (N + 1))‖ ≤
        10 ^ 30 * (l + 4) / (‖hp τ‖ * N) := by
  obtain ⟨hl1, hl2⟩ := hl
  obtain ⟨E, hE4, hE⟩ := hE
  have hc := c0_pos (q := q) (l := l)
  set c := c0 q l with hcd
  have hw := wt_nonneg (q := q)
  have hρ2 := one_le_wt hq
  have hρ : 1 ≤ wt q := by linarith
  have hn := half_le_norm_hp τ
  set n := ‖hp τ‖ with hnd
  have hn0 : 0 < n := by linarith
  have hnn : 1 / 4 ≤ n ^ 2 := by nlinarith
  have hL : (0:ℝ) < l + 4 := by positivity
  have hcl : c * (l + 4) ≤ 1 / 10 ^ 13 := by rw [le_div_iff₀ (by positivity)]; exact hl2
  have hc13 : c ≤ 1 / 10 ^ 13 := by nlinarith
  set b : ℝ := c / (115600 * n ^ 2) with hb
  have hb0 : 0 < b := by positivity
  have hbc : b ≤ c := by
    rw [hb, div_le_iff₀ (by positivity)]; nlinarith
  have hω : (1:ℝ) ≤ 1 + b := by linarith
  have hω0 : (0:ℝ) ≤ 1 + b := by linarith
  have hωρ : 1 + b + 1 / 4 ≤ wt q := by linarith [show (1:ℝ) / 10 ^ 13 ≤ 1 / 4 by norm_num]
  have hωl : (1 + b) ^ l ≤ 2 := by
    have h1 : (1 + b) ^ l ≤ Real.exp (b * l) := by
      rw [mul_comm, Real.exp_nat_mul]
      exact pow_le_pow_left₀ hω0 (by linarith [Real.add_one_le_exp b]) l
    have h2 : b * l ≤ 1 / 2 := by
      have : b * l ≤ c * (l + 4) := mul_le_mul hbc (by linarith) (by positivity) hc.le
      linarith [show (1:ℝ) / 10 ^ 13 ≤ 1 / 2 by norm_num]
    have h3 : Real.exp (1 / 2) ≤ 2 := by
      have h4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
    exact h1.trans ((Real.exp_le_exp.2 h2).trans h3)
  -- the data of one renewal equation
  have data : ∀ σ : ℝ, ‖hp σ‖ = n → ∃ J : PowerSeries ℂ, J * HS l A B σ = 1 ∧ W (wt q) J (98 / n ^ 2) ∧
      W (wt q) (ES l A B * J) (1274 / n ^ 2) ∧ KK l A B σ = c * ev (ES l A B * J) ∧
      Renewal b 147274400 (c * (1274 / n ^ 2 * (l + 4) * 2)) (KK l A B σ) (shiftTl c l (ES l A B * J))
        (chiS l A B (pt σ)) := by
    intro σ hσ
    obtain ⟨J, h1, h2, h3⟩ := HS_inv hq hl1 hAB σ
    rw [hσ] at h2 h3
    have h4 : W (wt q) (ES l A B * J) (1274 / n ^ 2) := (ES_W.mul hw h2).mono (le_of_eq (by ring))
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
    · -- the real part
      have h7 : (KK l A B σ).re = c * (E * ((ev (HS l A B σ)).re / Complex.normSq (ev (HS l A B σ)))) := by
        rw [KK, hE, Complex.re_ofReal_mul, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
      have h8 : Complex.normSq (ev (HS l A B σ)) ≤ (85 * n ^ 2) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hH.norm_ev hρ) 2
      have h9 : 0 < Complex.normSq (ev (HS l A B σ)) := Complex.normSq_pos.2 (right_ne_zero_of_mul_eq_one h5)
      have h10 : 1 / (14450 * n ^ 2) ≤ (ev (HS l A B σ)).re / Complex.normSq (ev (HS l A B σ)) := by
        rw [div_le_div_iff₀ (by positivity) h9]
        nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 14450 * n ^ 2)]
      rw [h7, hb]
      calc 2 * (c / (115600 * n ^ 2)) = c * (1 / 4 * (1 / (14450 * n ^ 2))) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    · rw [h6, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      refine (mul_le_mul_of_nonneg_left (h4.norm_ev hρ) hc.le).trans (le_of_eq ?_)
      rw [hb]; field_simp; norm_num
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
  have hodd : W (wt q) (ES l A B * J₁ - ES l A B * J₂) (1498224 / n ^ 3) := by
    have e : ES l A B * J₁ - ES l A B * J₂ = ES l A B * (J₁ * J₂ * (HS l A B (-τ) - HS l A B τ)) := by
      linear_combination (ES l A B * J₂) * a1 - (ES l A B * J₁) * b1
    rw [e]
    refine (ES_W.mul hw ((a2.mul hw b2).mul hw (HS_odd τ))).mono (le_of_eq ?_)
    rw [← hnd]; field_simp; norm_num
  have hη : (1 + 147274400) * (c * (1274 / n ^ 2 * (l + 4) * 2)) ≤ 1 / 2 := by
    have h1 : 1274 / n ^ 2 ≤ 5096 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc (1 + 147274400) * (c * (1274 / n ^ 2 * (l + 4) * 2)) ≤ (1 + 147274400) * (c * (5096 * (l + 4) * 2)) := by gcongr
      _ = (147274401 * 10192) * (c * (l + 4)) := by ring
      _ ≤ (147274401 * 10192) * (1 / 10 ^ 13) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have hθ : W (1 + b) (shiftTl c l (ES l A B * J₁) - shiftTl c l (ES l A B * J₂))
      (c * (1498224 / n ^ 3 * (l + 4) * 2)) := by
    rw [shiftTl_sub hρ a3 b3]
    refine (shiftTl_W hω hωρ hodd c l).mono ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
    gcongr
  have hD : ‖KK l A B τ - KK l A B (-τ)‖ / b ≤ 1498224 * 115600 / n := by
    rw [a4, b4, ← mul_sub, ← ev_sub hρ a3 b3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
      div_le_iff₀ hb0]
    refine (mul_le_mul_of_nonneg_left (hodd.norm_ev hρ) hc.le).trans (le_of_eq ?_)
    rw [hb]; field_simp
  have main := renewal_odd hb0 a5 b5 hη hθ N
  simp only [chiS, coeff_mk] at main
  set Z := ‖(chi l A B (pt τ) N - chi l A B (pt (-τ)) N) -
      (((1 + KK l A B τ)⁻¹) ^ (N + 1) - ((1 + KK l A B (-τ))⁻¹) ^ (N + 1))‖
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : Z * (1 + b) ^ N ≤ 10 ^ 24 * (c * (l + 4)) / n ^ 3 := by
    refine main.trans ?_
    calc _ ≤ 6 * (1 + 147274400) * (c * (1274 / n ^ 2 * (l + 4) * 2)) * (1498224 * 115600 / n) +
          4 * (1 + 147274400) * (c * (1498224 / n ^ 3 * (l + 4) * 2)) := by gcongr
      _ = (6 * 147274401 * 2548 * (1498224 * 115600) + 4 * 147274401 * 1498224 * 2) * (c * (l + 4)) / n ^ 3 := by
          field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  have h2 : N * b ≤ (1 + b) ^ N := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ b by linarith) N
    linarith
  have h3 : Z * (N * b) ≤ 10 ^ 24 * (c * (l + 4)) / n ^ 3 :=
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h1
  rw [le_div_iff₀ (by positivity)]
  have h4 : Z * (n * N) = Z * (N * b) * (115600 * n ^ 3 / c) := by rw [hb]; field_simp
  rw [h4]
  calc _ ≤ 10 ^ 24 * (c * (l + 4)) / n ^ 3 * (115600 * n ^ 3 / c) := by gcongr
    _ = 10 ^ 24 * 115600 * (l + 4) := by field_simp
    _ ≤ _ := by gcongr; norm_num

end LittThreshold
