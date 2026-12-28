import ZeilbergerUnfairBet.Exact.PowExp

/-!
# The characteristic function to second order, uniformly in the words
-/

open Finset PowerSeries

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q}

/-- The quotient `E / H`. -/
noncomputable def QS (l : ℕ) (A B : ℕ → Fin q) (τ : ℝ) : PowerSeries ℂ := ES l A B * (HS l A B τ)⁻¹

/-- `q ^ (-l) (l f(1) + f'(1))` for `f = E / H`. -/
noncomputable def rr (l : ℕ) (A B : ℕ → Fin q) (τ : ℝ) : ℂ := ev (shiftTl (c0 q l) l (QS l A B τ))

/-- The second term divided by `exp (- N K)`. -/
noncomputable def TT (l : ℕ) (A B : ℕ → Fin q) (N : ℕ) (τ : ℝ) : ℂ :=
  rr l A B τ - N * KK l A B τ * rr l A B τ - KK l A B τ + N * KK l A B τ ^ 2 / 2

/-- The word length is large enough for the second order. -/
def Large2 (q l : ℕ) : Prop := Large q l ∧ c0 q l * (l + 4) ^ 2 * 10 ^ 16 ≤ 1

theorem QS_data (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) (τ : ℝ) :
    HS l A B τ * (HS l A B τ)⁻¹ = 1 ∧ W (wt q) (HS l A B τ)⁻¹ (98 / ‖hp τ‖ ^ 2) ∧
      W (wt q) (QS l A B τ) (1274 / ‖hp τ‖ ^ 2) ∧ KK l A B τ = c0 q l * ev (QS l A B τ) := by
  have hw := wt_nonneg (q := q)
  have hρ : 1 ≤ wt q := by linarith [one_le_wt hq]
  obtain ⟨J, h1, h2, -⟩ := HS_inv hq hl.1 hAB τ
  have hc : constantCoeff (HS l A B τ) ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h1
    rw [map_mul, h0, mul_zero, map_one] at this
    exact zero_ne_one this
  have hJ : J = (HS l A B τ)⁻¹ := (PowerSeries.eq_inv_iff_mul_eq_one hc).2 h1
  rw [hJ] at h1 h2
  have h3 : W (wt q) (QS l A B τ) (1274 / ‖hp τ‖ ^ 2) := (ES_W.mul hw h2).mono (le_of_eq (by ring))
  refine ⟨by rw [mul_comm]; exact h1, h2, h3, ?_⟩
  have h5 : ev (HS l A B τ)⁻¹ * ev (HS l A B τ) = 1 := by rw [← ev_mul hρ h2 (HS_W τ), h1, ev_one]
  have h6 : ev (HS l A B τ) ≠ 0 := right_ne_zero_of_mul_eq_one h5
  rw [KK, QS, ev_mul hρ ES_W h2]
  congr 1
  field_simp
  linear_combination (-ev (ES l A B)) * h5

theorem KK_norm (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) (τ : ℝ) :
    ‖KK l A B τ‖ ≤ 1274 * c0 q l / ‖hp τ‖ ^ 2 := by
  obtain ⟨-, -, h3, h4⟩ := QS_data hq hl hAB τ
  have hc := c0_pos (q := q) (l := l)
  rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  refine (mul_le_mul_of_nonneg_left (h3.norm_ev (by linarith [one_le_wt hq])) hc.le).trans (le_of_eq (by ring))

theorem KK_re (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i)
    (hE : ∃ x : ℝ, 1 / 4 ≤ x ∧ ev (ES l A B) = x) (τ : ℝ) :
    2 * (c0 q l / (115600 * ‖hp τ‖ ^ 2)) ≤ (KK l A B τ).re := by
  obtain ⟨E, hE4, hE⟩ := hE
  have hc := c0_pos (q := q) (l := l)
  have hn := half_le_norm_hp τ
  have hn0 : 0 < ‖hp τ‖ := by linarith
  have hρ : 1 ≤ wt q := by linarith [one_le_wt hq]
  obtain ⟨h1, h2, -, -⟩ := QS_data hq hl hAB τ
  obtain ⟨_, _, _, h3⟩ := HS_inv hq hl.1 hAB τ
  have hH := HS_W (l := l) (A := A) (B := B) τ
  have h5 : ev (HS l A B τ) * ev (HS l A B τ)⁻¹ = 1 := by rw [← ev_mul hρ hH h2, h1, ev_one]
  have h7 : (KK l A B τ).re = c0 q l * (E * ((ev (HS l A B τ)).re / Complex.normSq (ev (HS l A B τ)))) := by
    rw [KK, hE, Complex.re_ofReal_mul, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
  have h8 : Complex.normSq (ev (HS l A B τ)) ≤ (85 * ‖hp τ‖ ^ 2) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hH.norm_ev hρ) 2
  have h9 : 0 < Complex.normSq (ev (HS l A B τ)) := Complex.normSq_pos.2 (left_ne_zero_of_mul_eq_one h5)
  have h10 : 1 / (14450 * ‖hp τ‖ ^ 2) ≤ (ev (HS l A B τ)).re / Complex.normSq (ev (HS l A B τ)) := by
    rw [div_le_div_iff₀ (by positivity) h9]
    nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 14450 * ‖hp τ‖ ^ 2)]
  rw [h7]
  calc _ = c0 q l * (1 / 4 * (1 / (14450 * ‖hp τ‖ ^ 2))) := by field_simp; norm_num
    _ ≤ _ := by gcongr

/-- The bounds of the tail. -/
theorem tail_data (hq : 2 ≤ q) (hl : Large q l) (f : PowerSeries ℂ) {d : ℝ} (hf : W (wt q) f d) :
    ‖ev (shiftTl (c0 q l) l f)‖ ≤ 3 * c0 q l * (l + 4) * d ∧
    W (1 + 1 / (2 * (l + 4) : ℝ)) (tl (shiftTl (c0 q l) l f)) (6 * c0 q l * (l + 4) ^ 2 * d) ∧
    (1 - X) * tl (shiftTl (c0 q l) l f) = C (ev (shiftTl (c0 q l) l f)) - shiftTl (c0 q l) l f ∧
    ev (shiftTl (c0 q l) l f) = ev (shiftTl (c0 q l) l f) := by
  have hc := c0_pos (q := q) (l := l)
  have hL : (0:ℝ) < l + 4 := by positivity
  have hL4 : (4:ℝ) ≤ l + 4 := by linarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  have hd := hf.nonneg
  set s : ℝ := 1 / (l + 4) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL4
  have hω1 : (1:ℝ) ≤ 1 + s := by linarith
  have hpow : (1 + s) ^ l ≤ 3 := by
    have h1 : (1 + s) ^ l ≤ Real.exp (s * l) := by
      rw [mul_comm, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp s]) l
    have h2 : s * l ≤ 1 := by rw [hs, div_mul_eq_mul_div, one_mul, div_le_one hL]; linarith
    exact h1.trans ((Real.exp_le_exp.2 h2).trans (by linarith [Real.exp_one_lt_d9]))
  have h1 := shiftTl_W hω1 (by linarith [one_le_wt hq]) hf (c0 q l) l
  rw [Complex.norm_real, Real.norm_of_nonneg hc.le] at h1
  have h2 : W (1 + s) (shiftTl (c0 q l) l f) (3 * c0 q l * (l + 4) * d) := h1.mono (by
    calc c0 q l * (d * (l + 4) * (1 + s) ^ l) ≤ c0 q l * (d * (l + 4) * 3) := by gcongr
      _ = _ := by ring)
  have hhalf : 1 / (2 * (l + 4) : ℝ) = s / 2 := by rw [hs]; field_simp
  refine ⟨h2.norm_ev hω1, ?_, tl_mul hω1 h2, rfl⟩
  rw [hhalf]
  refine (tl_W (by linarith) hω1 (by linarith) h2).mono (le_of_eq ?_)
  rw [hs]; field_simp; ring

set_option maxHeartbeats 1600000 in
theorem chi_expand (hq : 2 ≤ q) {Y : ℝ} (hY : 1 ≤ Y) : ∃ D, 0 < D ∧ ∀ l, Large2 q l → Y * (c0 q l * (l + 4)) * 10 ^ 11 ≤ 1 →
    ∀ A B : ℕ → Fin q, (∃ i < l, A i ≠ B i) → (∃ x : ℝ, 1 / 4 ≤ x ∧ ev (ES l A B) = x) → ∀ (τ : ℝ) (N : ℕ), 0 < N → N * c0 q l ≤ Y →
      ‖chi l A B (pt τ) N - Complex.exp (-(N * KK l A B τ)) * (1 + TT l A B N τ)‖ ≤
        D * (c0 q l * (l + 4) ^ 3 / N + c0 q l ^ 2 * (l + 4) ^ 4) / ‖hp τ‖ ^ 2 := by
  refine ⟨10 ^ 50 * Y ^ 2, by positivity, fun l hl hl3 A B hAB hE τ N hN hNY => ?_⟩
  obtain ⟨hl1, hl2⟩ := hl
  obtain ⟨-, h2, h3, h4⟩ := QS_data hq hl1 hAB τ
  have hc := c0_pos (q := q) (l := l)
  have hn := half_le_norm_hp τ
  set n := ‖hp τ‖ with hnd
  set c := c0 q l with hcd
  have hn0 : 0 < n := by linarith
  have hnn : 1 / 4 ≤ n ^ 2 := by nlinarith
  have hn1 : 1 / n ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hL4 : (4:ℝ) ≤ l + 4 := by linarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  have hL : (0:ℝ) < l + 4 := by linarith
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hY0 : 0 < Y := by linarith
  have hρ : 1 ≤ wt q := by linarith [one_le_wt hq]
  obtain ⟨t1, t2, t3, -⟩ := tail_data hq hl1 _ h3
  have hre := KK_re hq hl1 hAB hE τ
  have hKn := KK_norm hq hl1 hAB τ
  rw [← hnd, ← hcd] at hre hKn
  set K := KK l A B τ with hKd
  change ‖rr l A B τ‖ ≤ _ at t1
  change _ = C (rr l A B τ) - _ at t3
  set r := rr l A B τ with hrd
  have hc2 : c * (l + 4) ^ 2 ≤ 1 / 10 ^ 16 := by rw [le_div_iff₀ (by positivity)]; exact hl2
  have hc1 : c * (l + 4) ≤ 1 / 10 ^ 16 := le_trans (by nlinarith [mul_pos hc hL]) hc2
  have hc0' : c ≤ 1 / 10 ^ 16 := le_trans (by nlinarith) hc1
  set b := c / (115600 * n ^ 2) with hb
  have hb0 : 0 < b := by positivity
  have hbc : b ≤ c := by rw [hb, div_le_iff₀ (by positivity)]; nlinarith
  have hθe : 6 * c * (l + 4) ^ 2 * (1274 / n ^ 2) = 7644 * (c * (l + 4) ^ 2) / n ^ 2 := by ring
  have hre' : 3 * c * (l + 4) * (1274 / n ^ 2) = 3822 * (c * (l + 4)) / n ^ 2 := by ring
  rw [hre'] at t1; rw [hθe] at t2
  set θ := 7644 * (c * (l + 4) ^ 2) / n ^ 2 with hθ
  have hθ2 : θ ≤ 30576 * (c * (l + 4) ^ 2) := by
    rw [hθ, div_eq_mul_one_div]
    calc 7644 * (c * (l + 4) ^ 2) * (1 / n ^ 2) ≤ 7644 * (c * (l + 4) ^ 2) * 4 := by gcongr
      _ = _ := by ring
  have hr2 : ‖r‖ ≤ 15288 * (c * (l + 4)) := t1.trans (by
    rw [div_eq_mul_one_div]
    calc 3822 * (c * (l + 4)) * (1 / n ^ 2) ≤ 3822 * (c * (l + 4)) * 4 := by gcongr
      _ = _ := by ring)
  have hbs : b ≤ 1 / (2 * (l + 4)) := by
    rw [le_div_iff₀ (by positivity)]
    calc b * (2 * (l + 4)) ≤ c * (2 * (l + 4)) := by gcongr
      _ = 2 * (c * (l + 4)) := by ring
      _ ≤ 1 := by linarith
  have heq : (1 - X + (C K - (1 - X) * shiftTl c l (QS l A B τ))) * chiS l A B (pt τ) = 1 := by
    rw [h4, shiftTl_eq hρ h3]
    have h7 := HS_mul l A B hAB τ
    obtain ⟨h1, -⟩ := QS_data hq hl1 hAB τ
    have h8 : (C (c : ℂ) : PowerSeries ℂ) = C ((q : ℂ)⁻¹ ^ l) := by rw [hcd, c0]; push_cast; rfl
    rw [h8, QS]
    linear_combination (HS l A B τ)⁻¹ * h7 - ((1 - X) * chiS l A B (pt τ) - 1) * h1
  have key := second (M := 147274400) (s := 1 / (2 * (l + 4))) hb0 (by linarith) hbs (by norm_num) hre
    (hKn.trans (le_of_eq (by rw [hb]; field_simp; norm_num)))
    (hr2.trans (by linarith)) t3 t2 (by linarith) heq N
  simp only [chiS, coeff_mk] at key
  set u := 15288 * (c * (l + 4)) / n ^ 2 with hu
  have hKu : ‖K‖ ≤ u := hKn.trans (by rw [hu]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity))
  have hru : ‖r‖ ≤ u := t1.trans (by rw [hu]; gcongr; norm_num)
  have hu4 : u ≤ 61152 * (c * (l + 4)) := by
    rw [hu, div_eq_mul_one_div]
    calc 15288 * (c * (l + 4)) * (1 / n ^ 2) ≤ 15288 * (c * (l + 4)) * 4 := by gcongr
      _ = _ := by ring
  have hu0 : 0 ≤ u := by positivity
  have hNK : N * ‖K‖ ≤ 5096 * Y := by
    calc N * ‖K‖ ≤ N * (1274 * c * (1 / n ^ 2)) := by gcongr; exact hKn.trans (le_of_eq (by ring))
      _ ≤ N * (1274 * c * 4) := by gcongr
      _ = 5096 * (N * c) := by ring
      _ ≤ _ := by gcongr
  have hYu : 100 * (5096 * Y) * u ≤ 1 := by
    calc 100 * (5096 * Y) * u ≤ 100 * (5096 * Y) * (61152 * (c * (l + 4))) := by gcongr
      _ = 31163059200 * (Y * (c * (l + 4))) := by ring
      _ ≤ 1 := by linarith
  have key2 := pow_exp (Y := 5096 * Y) (by linarith) hKu hru hNK (le_trans (by positivity) hre) hYu
  · have hT : (1 + 1 / (2 * (l + 4) : ℝ)) ^ N ≥ N / (2 * (l + 4)) := by
      have h0 : (0:ℝ) ≤ 1 / (2 * (l + 4)) := by positivity
      have := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 / (2 * (l + 4)) by linarith) N
      rw [mul_one_div] at this; linarith
    have h5 : θ / (1 + 1 / (2 * (l + 4) : ℝ)) ^ N ≤ 15288 * (c * (l + 4) ^ 3 / N) / n ^ 2 := by
      calc θ / (1 + 1 / (2 * (l + 4) : ℝ)) ^ N ≤ θ / (N / (2 * (l + 4))) := by gcongr
        _ = _ := by rw [hθ]; field_simp; norm_num
    have h6 : ‖K‖ * θ ≤ 10 ^ 9 * (c ^ 2 * (l + 4) ^ 4) / n ^ 2 := by
      calc ‖K‖ * θ ≤ (1274 * c / n ^ 2) * (30576 * (c * (l + 4) ^ 2)) := by gcongr
        _ = 38953824 * (c ^ 2 * (l + 4) ^ 2 * 1) / n ^ 2 := by ring
        _ ≤ 10 ^ 9 * (c ^ 2 * (l + 4) ^ 2 * (l + 4) ^ 2) / n ^ 2 := by gcongr <;> nlinarith
        _ = _ := by ring
    have h7 : θ ^ 2 ≤ 10 ^ 9 * (c ^ 2 * (l + 4) ^ 4) / n ^ 2 := by
      calc θ ^ 2 = θ * θ := sq θ
        _ ≤ (7644 * (c * (l + 4) ^ 2) / n ^ 2) * (30576 * (c * (l + 4) ^ 2)) := by gcongr
        _ = 233722944 * (c ^ 2 * (l + 4) ^ 4) / n ^ 2 := by ring
        _ ≤ _ := by gcongr; norm_num
    have h8 : u ^ 2 ≤ 10 ^ 10 * (c ^ 2 * (l + 4) ^ 4) / n ^ 2 := by
      calc u ^ 2 = u * u := sq u
        _ ≤ (15288 * (c * (l + 4)) / n ^ 2) * (61152 * (c * (l + 4))) := by gcongr
        _ = 934891776 * (c ^ 2 * (l + 4) ^ 2 * 1) / n ^ 2 := by ring
        _ ≤ 10 ^ 10 * (c ^ 2 * (l + 4) ^ 2 * (l + 4) ^ 2) / n ^ 2 := by gcongr <;> nlinarith
        _ = _ := by ring
    set P := c * (l + 4) ^ 3 / N with hP
    set Q := c ^ 2 * (l + 4) ^ 4 with hQ
    have hP0 : 0 ≤ P := by positivity
    have hQ0 : 0 ≤ Q := by positivity
    have h9 : chi l A B (pt τ) N - Complex.exp (-(N * K)) * (1 + TT l A B N τ) =
        (chi l A B (pt τ) N - (1 - r)⁻¹ * ((1 + K / (1 - r))⁻¹) ^ (N + 1)) + ((1 - r)⁻¹ * ((1 + K / (1 - r))⁻¹) ^ (N + 1) -
          Complex.exp (-(N * K)) * (1 + (r - N * K * r - K + N * K ^ 2 / 2))) := by rw [TT]; ring
    rw [h9]
    refine (norm_add_le _ _).trans ((add_le_add key key2).trans ?_)
    have hY2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    calc _ ≤ 10 ^ 5 * 147274400 ^ 3 * (15288 * P / n ^ 2 + 10 ^ 9 * Q / n ^ 2 + 10 ^ 9 * Q / n ^ 2) +
          1000 * (5096 * Y) ^ 2 * (10 ^ 10 * Q / n ^ 2) := by gcongr
      _ = (10 ^ 5 * 147274400 ^ 3 * 15288 * 1 * P + (10 ^ 5 * 147274400 ^ 3 * (2 * 10 ^ 9) * 1 + 1000 * 5096 ^ 2 * 10 ^ 10 * Y ^ 2) * Q) / n ^ 2 := by ring
      _ ≤ (10 ^ 5 * 147274400 ^ 3 * 15288 * Y ^ 2 * P + (10 ^ 5 * 147274400 ^ 3 * (2 * 10 ^ 9) * Y ^ 2 + 1000 * 5096 ^ 2 * 10 ^ 10 * Y ^ 2) * Q) / n ^ 2 := by gcongr
      _ = ((10 ^ 5 * 147274400 ^ 3 * 15288) * (Y ^ 2 * P) + (10 ^ 5 * 147274400 ^ 3 * (2 * 10 ^ 9) + 1000 * 5096 ^ 2 * 10 ^ 10) * (Y ^ 2 * Q)) / n ^ 2 := by ring
      _ ≤ (10 ^ 50 * (Y ^ 2 * P) + 10 ^ 50 * (Y ^ 2 * Q)) / n ^ 2 := by gcongr <;> norm_num
      _ = _ := by ring

end LittExact
