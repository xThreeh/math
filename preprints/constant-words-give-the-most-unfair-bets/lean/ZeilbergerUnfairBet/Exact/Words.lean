import ZeilbergerUnfairBet.Exact.Line

/-!
# The difference of the probabilities to second order
-/

open MeasureTheory Set Filter Topology PowerSeries

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q}

/-! ### The derivative at `X = 1` -/

theorem W_one {ω : ℝ} (hω : 0 ≤ ω) : W ω (0 : PowerSeries ℂ) 0 := fun N => by simp [pw]

theorem one_sub_X_ne : (1 - X : PowerSeries ℂ) ≠ 0 := fun h => by
  have := congrArg constantCoeff h
  simp at this

theorem ev_tl_mul {ρ c d : ℝ} (hρ : 1 < ρ) {f g : PowerSeries ℂ} (hf : W ρ f c) (hg : W ρ g d) :
    ev (tl (f * g)) = ev (tl f) * ev g + ev f * ev (tl g) := by
  have h0 : (0:ℝ) ≤ ρ := by linarith
  have h1 := tl_mul hρ.le hf
  have h2 := tl_mul hρ.le hg
  have h3 := tl_mul hρ.le (hf.mul h0 hg)
  have e : tl (f * g) = tl f * g + C (ev f) * tl g := by
    refine mul_left_cancel₀ one_sub_X_ne ?_
    rw [h3, ev_mul hρ.le hf hg, map_mul]
    linear_combination (-g) * h1 - C (ev f) * h2
  have t1 := tl_W (by norm_num : (0:ℝ) ≤ 1) hρ.le hρ hf
  have t2 := tl_W (by norm_num : (0:ℝ) ≤ 1) hρ.le hρ hg
  have g1 := W_weight (by norm_num : (0:ℝ) ≤ 1) hρ.le hg
  rw [e, ev_add le_rfl (t1.mul zero_le_one g1) ((W.C _).mul zero_le_one t2), ev_mul le_rfl t1 g1, ev_mul le_rfl (W.C _) t2, ev_C]

theorem ev_tl_add {ρ c d : ℝ} (hρ : 1 < ρ) {f g : PowerSeries ℂ} (hf : W ρ f c) (hg : W ρ g d) :
    ev (tl (f + g)) = ev (tl f) + ev (tl g) := by
  have h0 : (0:ℝ) ≤ ρ := by linarith
  have e : tl (f + g) = tl f + tl g := by
    refine mul_left_cancel₀ one_sub_X_ne ?_
    rw [tl_mul hρ.le (hf.add h0 hg), ev_add hρ.le hf hg, map_add]
    linear_combination -(tl_mul hρ.le hf) - tl_mul hρ.le hg
  rw [e, ev_add le_rfl (tl_W zero_le_one hρ.le hρ hf) (tl_W zero_le_one hρ.le hρ hg)]

theorem ev_tl_sub {ρ c d : ℝ} (hρ : 1 < ρ) {f g : PowerSeries ℂ} (hf : W ρ f c) (hg : W ρ g d) :
    ev (tl (f - g)) = ev (tl f) - ev (tl g) := by
  rw [tl_sub hρ.le hf hg, ev_sub le_rfl (tl_W zero_le_one hρ.le hρ hf) (tl_W zero_le_one hρ.le hρ hg)]

theorem ev_tl_C (a : ℂ) : ev (tl (C a)) = 0 := by
  have e : tl (C a) = 0 := by
    refine mul_left_cancel₀ one_sub_X_ne ?_
    rw [tl_mul (ρ := 2) (by norm_num) (W.C a), ev_C]; ring
  rw [e]; simp [ev]

theorem ev_tl_one : ev (tl (1 : PowerSeries ℂ)) = 0 := by simpa using ev_tl_C 1

/-- The value of the derivative of the overlaps. -/
noncomputable def dd (l : ℕ) (u v : ℕ → Fin q) : ℂ := ev (tl (ov l u v))

theorem ev_shiftTl {ρ d : ℝ} (hρ : 1 < ρ) {f : PowerSeries ℂ} (hf : W ρ f d) (a : ℂ) (l : ℕ) :
    ev (shiftTl a l f) = a * (l * ev f + ev (tl f)) := by
  have hX : ∀ k, W (1:ℝ) (X ^ k : PowerSeries ℂ) 1 := fun k => by simpa using W.X_pow (ω := 1) zero_le_one k
  have eX : ∀ k, ev (X ^ k : PowerSeries ℂ) = 1 := fun k => by
    rw [ev, tsum_eq_single k fun n hn => by rw [coeff_X_pow, if_neg hn]]; simp [coeff_X_pow]
  have hS : ∀ k, W (1:ℝ) (∑ i ∈ Finset.range k, X ^ i : PowerSeries ℂ) k ∧ ev (∑ i ∈ Finset.range k, X ^ i : PowerSeries ℂ) = k := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using W_one zero_le_one, by simp [ev]⟩
    | succ k ih =>
      rw [Finset.sum_range_succ]
      refine ⟨by push_cast; exact ih.1.add zero_le_one (hX k), ?_⟩
      rw [ev_add le_rfl ih.1 (hX k), ih.2, eX]; push_cast; ring
  have t1 := tl_W (by norm_num : (0:ℝ) ≤ 1) hρ.le hρ hf
  have a1 := (W.C (ω := 1) (ev f)).mul zero_le_one (hS l).1
  have a2 := (hX l).mul zero_le_one t1
  rw [shiftTl, ev_mul le_rfl (W.C _) (a1.add zero_le_one a2), ev_C, ev_add le_rfl a1 a2, ev_mul le_rfl (W.C _) (hS l).1, ev_C,
    (hS l).2, ev_mul le_rfl (hX l) t1, eX]
  ring

/-! ### The parameters of a pair -/

/-- The value of `H` at `X = 1`. -/
noncomputable def Hv (l : ℕ) (A B : ℕ → Fin q) (τ : ℝ) : ℂ :=
  (hp τ + vv l A A) * (hp (-τ) + vv l B B) - vv l B A * vv l A B

/-- The derivative of `H` at `X = 1`. -/
noncomputable def dH (l : ℕ) (A B : ℕ → Fin q) (τ : ℝ) : ℂ :=
  dd l A A * (hp (-τ) + vv l B B) + (hp τ + vv l A A) * dd l B B - (dd l B A * vv l A B + vv l B A * dd l A B)

/-- The derivative of `E` at `X = 1`. -/
noncomputable def dE (l : ℕ) (A B : ℕ → Fin q) : ℂ := dd l A A + dd l B B - dd l B A - dd l A B

/-- `E / H` at `X = 1`. -/
noncomputable def kk (l : ℕ) (A B : ℕ → Fin q) (τ : ℝ) : ℂ := eW l A B / Hv l A B τ

/-- The derivative of `E / H` at `X = 1`, plus `l E / H`. -/
noncomputable def rk (l : ℕ) (A B : ℕ → Fin q) (τ : ℝ) : ℂ :=
  l * kk l A B τ + (dE l A B / Hv l A B τ - eW l A B * dH l A B τ / Hv l A B τ ^ 2)

theorem ev_HS' (hq : 2 ≤ q) (τ : ℝ) : ev (HS l A B τ) = Hv l A B τ := by
  have hw := wt_nonneg (q := q)
  have hρ : 1 ≤ wt q := by linarith [one_le_wt hq]
  have w1 := (W.C (ω := wt q) (hp τ)).add hw (ov_W (l := l) A A)
  have w2 := (W.C (ω := wt q) (hp (-τ))).add hw (ov_W (l := l) B B)
  rw [HS, ev_sub hρ (w1.mul hw w2) ((ov_W B A).mul hw (ov_W A B)), ev_mul hρ w1 w2, ev_mul hρ (ov_W B A) (ov_W A B),
    ev_add hρ (W.C _) (ov_W A A), ev_add hρ (W.C _) (ov_W B B), ev_C, ev_C, ev_ov, ev_ov, ev_ov, ev_ov, Hv]

theorem ev_tl_HS (hq : 2 ≤ q) (τ : ℝ) : ev (tl (HS l A B τ)) = dH l A B τ := by
  have hw := wt_nonneg (q := q)
  have hρ : 1 < wt q := by linarith [one_le_wt hq]
  have w1 := (W.C (ω := wt q) (hp τ)).add hw (ov_W (l := l) A A)
  have w2 := (W.C (ω := wt q) (hp (-τ))).add hw (ov_W (l := l) B B)
  rw [HS, ev_tl_sub hρ (w1.mul hw w2) ((ov_W B A).mul hw (ov_W A B)), ev_tl_mul hρ w1 w2, ev_tl_mul hρ (ov_W B A) (ov_W A B),
    ev_tl_add hρ (W.C _) (ov_W A A), ev_tl_add hρ (W.C _) (ov_W B B), ev_add hρ.le (W.C _) (ov_W A A),
    ev_add hρ.le (W.C _) (ov_W B B), ev_C, ev_C, ev_tl_C, ev_tl_C, ev_ov, ev_ov, ev_ov, ev_ov, dH]
  simp only [dd, zero_add]

theorem ev_tl_ES (hq : 2 ≤ q) : ev (tl (ES l A B)) = dE l A B := by
  have hw := wt_nonneg (q := q)
  have hρ : 1 < wt q := by linarith [one_le_wt hq]
  have w1 := (W.one).add hw (ov_W (l := l) A A)
  have w2 := w1.add hw (ov_W (l := l) B B)
  have w3 := w2.sub hw (ov_W (l := l) B A)
  rw [ES, ev_tl_sub hρ w3 (ov_W A B), ev_tl_sub hρ w2 (ov_W B A), ev_tl_add hρ w1 (ov_W B B), ev_tl_add hρ W.one (ov_W A A),
    ev_tl_one, dE]
  simp only [dd, zero_add]

theorem values (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) (τ : ℝ) :
    Hv l A B τ ≠ 0 ∧ KK l A B τ = c0 q l * kk l A B τ ∧ rr l A B τ = c0 q l * rk l A B τ := by
  have hρ : 1 < wt q := by linarith [one_le_wt hq]
  obtain ⟨h1, h2, h3, h4⟩ := QS_data hq hl hAB τ
  have hH := HS_W (l := l) (A := A) (B := B) τ
  have e1 : ev (HS l A B τ) * ev (HS l A B τ)⁻¹ = 1 := by rw [← ev_mul hρ.le hH h2, h1, ev_one]
  have e2 : ev (tl (HS l A B τ)) * ev (HS l A B τ)⁻¹ + ev (HS l A B τ) * ev (tl (HS l A B τ)⁻¹) = 0 := by
    rw [← ev_tl_mul hρ hH h2, h1, ev_tl_one]
  rw [ev_HS' hq] at e1 e2
  rw [ev_tl_HS hq] at e2
  have h0 : Hv l A B τ ≠ 0 := left_ne_zero_of_mul_eq_one e1
  have e3 : ev (HS l A B τ)⁻¹ = (Hv l A B τ)⁻¹ := (inv_eq_of_mul_eq_one_right e1).symm
  have e4 : ev (tl (HS l A B τ)⁻¹) = -(dH l A B τ / Hv l A B τ ^ 2) := by
    rw [e3] at e2
    field_simp
    field_simp at e2
    linear_combination e2
  refine ⟨h0, by rw [KK, ev_ES hq, ev_HS' hq, kk], ?_⟩
  rw [rr, ev_shiftTl hρ h3, QS, ev_mul hρ.le ES_W h2, ev_tl_mul hρ ES_W h2, e3, e4, ev_ES hq, ev_tl_ES hq, rk, kk]
  ring

theorem ov_tl_bound (hq : 2 ≤ q) (u v : ℕ → Fin q) : ‖dd l u v‖ ≤ 6 := by
  have h := one_le_wt hq
  have := (tl_W (by norm_num : (0:ℝ) ≤ 1) (by linarith) (by linarith) (ov_W (l := l) u v)).norm_ev le_rfl
  refine this.trans ?_
  rw [div_le_iff₀ (by linarith)]; linarith

theorem Hv_cont : Continuous (Hv l A B) := by
  have h1 := continuous_hp
  have h2 : Continuous fun τ => hp (-τ) := h1.comp continuous_neg
  exact ((h1.add continuous_const).mul (h2.add continuous_const)).sub continuous_const

theorem dH_cont : Continuous (dH l A B) := by
  have h1 := continuous_hp
  have h2 : Continuous fun τ => hp (-τ) := h1.comp continuous_neg
  exact ((continuous_const.mul (h2.add continuous_const)).add ((h1.add continuous_const).mul continuous_const)).sub continuous_const

theorem Hv_ne (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) (τ : ℝ) : Hv l A B τ ≠ 0 :=
  (values hq hl hAB τ).1

theorem kk_cont' (h0 : ∀ τ, Hv l A B τ ≠ 0) : Continuous (kk l A B) := by
  have h1 : Continuous fun τ => (Hv l A B τ)⁻¹ := (Hv_cont (l := l) (A := A) (B := B)).inv₀ h0
  generalize he : (eW l A B : ℂ) = e
  have h2 : Continuous fun τ => e * (Hv l A B τ)⁻¹ := continuous_const.mul h1
  refine h2.congr fun τ => ?_
  rw [kk, he, div_eq_mul_inv]

theorem kk_cont (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) : Continuous (kk l A B) :=
  kk_cont' (Hv_ne hq hl hAB)

theorem kk_ker (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) (hE : 1 / 4 ≤ eW l A B) : Ker (kk l A B) 1274 := by
  have hc := c0_pos (q := q) (l := l)
  refine ⟨⟨kk_cont hq hl hAB, fun τ => ?_⟩, fun τ => ?_⟩
  · have h := KK_norm hq hl hAB τ
    rw [(values hq hl hAB τ).2.1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le] at h
    refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) hc
    ring
  · have h := KK_re hq hl hAB ⟨_, hE, ev_ES hq⟩ τ
    rw [(values hq hl hAB τ).2.1, Complex.re_ofReal_mul] at h
    have h2 : 0 ≤ c0 q l * (kk l A B τ).re := le_trans (by positivity) h
    exact nonneg_of_mul_nonneg_right h2 hc

theorem rk_dec (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) : Dec (rk l A B) (3822 * (l + 4)) := by
  have hc := c0_pos (q := q) (l := l)
  refine ⟨?_, fun τ => ?_⟩
  · have h0 := fun τ => (values hq hl hAB τ).1
    refine (continuous_const.mul (continuous_const.div Hv_cont h0)).add ((continuous_const.div Hv_cont h0).sub
      ((continuous_const.mul dH_cont).div (Hv_cont.pow 2) fun τ => pow_ne_zero 2 (h0 τ)))
  · obtain ⟨-, -, h3, -⟩ := QS_data hq hl hAB τ
    have h := (tail_data hq hl _ h3).1
    change ‖rr l A B τ‖ ≤ _ at h
    rw [(values hq hl hAB τ).2.2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le] at h
    refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) hc
    ring

/-- The second term, without the exponential. -/
noncomputable def T1 (l : ℕ) (A B : ℕ → Fin q) (x : ℝ) (τ : ℝ) : ℂ :=
  rk l A B τ * (1 - x * kk l A B τ) - kk l A B τ + x / 2 * (kk l A B τ * kk l A B τ)

/-- The second term of the difference of the probabilities. -/
noncomputable def S2 (l : ℕ) (A B : ℕ → Fin q) (x : ℝ) : ℂ := Lc fun τ => T1 l A B x τ * Complex.exp (-(x * kk l A B τ))

theorem T1_dec (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) (hE : 1 / 4 ≤ eW l A B) {x : ℝ} (hx : 0 ≤ x) :
    ∃ C, Dec (T1 l A B x) C := by
  have hk := (kk_ker hq hl hAB hE).dec
  have h1 := (rk_dec hq hl hAB).mul (g := fun τ => 1 - x * kk l A B τ) (M := 1 + x * (4 * 1274))
    (continuous_const.sub (continuous_const.mul hk.cont)) fun τ => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
      gcongr
      exact hk.le4 τ
  exact ⟨_, (h1.sub hk).add ((hk.mul hk.cont hk.le4).smul (x / 2 : ℂ))⟩

set_option maxHeartbeats 1600000 in
theorem delta_second (hq : 2 ≤ q) {Y : ℝ} (hY : 1 ≤ Y) : ∃ D, 0 < D ∧ ∀ l, Large2 q l → Y * (c0 q l * (l + 4)) * 10 ^ 11 ≤ 1 →
    ∀ A B : ℕ → Fin q, (∃ i < l, A i ≠ B i) → 1 / 4 ≤ eW l A B → 0 ≤ gW l A B → ∀ N : ℕ, 0 < N → N * c0 q l ≤ Y →
      ‖dlt l A B N - gap (gW l A B) (Real.sqrt (tW l A B)) (N * c0 q l * eW l A B) - c0 q l * S2 l A B (N * c0 q l)‖ ≤
        D * (c0 q l * (l + 4) ^ 3 / N + c0 q l ^ 2 * (l + 4) ^ 4) := by
  obtain ⟨D, hD, hmain⟩ := chi_expand hq hY
  refine ⟨4 * D, by positivity, fun l hl hl3 A B hAB hE hg N hN hNY => ?_⟩
  have hl1 := hl.1
  have hc := c0_pos (q := q) (l := l)
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  set x : ℝ := N * c0 q l with hx
  have hx0 : 0 < x := by positivity
  have hker := kk_ker hq hl1 hAB hE
  obtain ⟨C1, hT1⟩ := T1_dec hq hl1 hAB hE hx0.le
  set B0 := D * (c0 q l * (l + 4) ^ 3 / N + c0 q l ^ 2 * (l + 4) ^ 4) with hB0
  have hB00 : 0 ≤ B0 := by positivity
  have hNK : ∀ τ, (N:ℂ) * KK l A B τ = x * kk l A B τ := fun τ => by
    rw [(values hq hl1 hAB τ).2.1, hx]; push_cast; ring
  have hTT : ∀ τ, TT l A B N τ = c0 q l * T1 l A B x τ := fun τ => by
    rw [TT, (values hq hl1 hAB τ).2.1, (values hq hl1 hAB τ).2.2, T1, hx]; push_cast; ring
  have d1 := hker.exp_dec hx0.le
  have d2 := (hker.dec_exp hT1 hx0.le).smul (c0 q l : ℂ)
  have d3 := d1.add d2
  set f : ℝ → ℂ := fun τ => (Complex.exp (-(x * kk l A B τ)) - 1) + c0 q l * (T1 l A B x τ * Complex.exp (-(x * kk l A B τ))) with hf
  have herr : ∀ τ, ‖chi l A B (pt τ) N - (1 + f τ)‖ ≤ B0 / ‖hp τ‖ ^ 2 := fun τ => by
    have := hmain l hl hl3 A B hAB ⟨_, hE, ev_ES hq⟩ τ N hN hNY
    rw [hNK, hTT] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; rw [hf]; ring
  obtain ⟨i1, e1⟩ := dlt_eq l A B N
  obtain ⟨i2, e2⟩ := integral_odd d3
  have hpar : Par (gW l A B) (tW l A B) (x * eW l A B) := by
    refine ⟨hg, ?_, ?_, mul_pos hx0 (by linarith)⟩
    · have h1 := (vv_le l B B).trans_lt (Gl_lt_one hq l)
      have h2 := vv_nonneg l A A
      rw [gW]; linarith
    · obtain ⟨_, _, _, h3⟩ := HS_inv hq hl1.1 hAB 0
      rw [ev_HS hq, norm_hp_sq, DD_re] at h3
      simp at h3
      nlinarith
  have hE0 : (eW l A B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hinv : (fun τ : ℝ => (DD (gW l A B) (tW l A B) τ)⁻¹) = fun τ => (eW l A B : ℂ)⁻¹ * kk l A B τ := by
    funext τ
    rw [← ev_HS hq, ev_HS' hq, kk, div_eq_mul_inv, inv_mul_cancel_left₀ hE0]
  have hK2 : Ker (fun τ : ℝ => (DD (gW l A B) (tW l A B) τ)⁻¹) (‖(eW l A B : ℂ)⁻¹‖ * 1274) := by
    rw [hinv]
    refine ⟨hker.dec.smul _, fun τ => ?_⟩
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.2 (by linarith)) (hker.re τ)
  have hgap := gap_line hpar ⟨_, hK2⟩
  have hfun : (fun τ : ℝ => Complex.exp (-(((x * eW l A B : ℝ) : ℂ) * (DD (gW l A B) (tW l A B) τ)⁻¹)) - 1) =
      fun τ => Complex.exp (-(x * kk l A B τ)) - 1 := by
    funext τ
    rw [congrFun hinv τ, Complex.ofReal_mul, mul_assoc, mul_inv_cancel_left₀ hE0]
  have hgap2 : (gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) : ℂ) = Lc fun τ => Complex.exp (-(x * kk l A B τ)) - 1 := by
    rw [hgap, hfun]
  have hLf : Lc f = gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) + c0 q l * S2 l A B x := by
    rw [hgap2, S2, ← Lc_smul, ← Lc_add d1 d2]
  have hpi := Real.pi_pos
  have h5 : ‖2 * (Real.pi * Complex.I) * (dlt l A B N - Lc f)‖ ≤ 4 * B0 * (2 * Real.pi) := by
    have e3 : 2 * (Real.pi * Complex.I) * (dlt l A B N - Lc f) = ∫ τ, ((chi l A B (pt τ) N - chi l A B (pt (-τ)) N) * wgt τ -
        (f τ - f (-τ)) * wgt τ) := by
      rw [integral_sub i1 i2, ← e1, e2]; ring
    rw [e3, ← integral_den_real, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_den.const_mul _) (Eventually.of_forall fun τ => ?_)
    have h6 : (chi l A B (pt τ) N - chi l A B (pt (-τ)) N) * (wgt τ : ℂ) - (f τ - f (-τ)) * wgt τ =
        ((chi l A B (pt τ) N - (1 + f τ)) - (chi l A B (pt (-τ)) N - (1 + f (-τ)))) * wgt τ := by ring
    have hn0 := hp_pos τ
    have h7 : ‖wgt τ‖ ≤ 2 := (norm_wgt τ).trans (by rw [div_le_iff₀ hn0]; linarith [half_le_norm_hp τ])
    have h8 := herr (-τ)
    rw [norm_hp_neg] at h8
    rw [h6, norm_mul, Complex.norm_real, ← norm_hp_sq]
    calc _ ≤ (B0 / ‖hp τ‖ ^ 2 + B0 / ‖hp τ‖ ^ 2) * 2 :=
          mul_le_mul ((norm_sub_le _ _).trans (add_le_add (herr τ) h8)) h7 (norm_nonneg _) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  rw [sub_sub, ← hLf]
  have h9 : ‖(2 * (Real.pi * Complex.I) : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos hpi]
  rw [norm_mul, h9, mul_comm] at h5
  refine (le_of_mul_le_mul_right h5 (by positivity)).trans (le_of_eq ?_)
  rw [hB0]; ring

end LittExact
