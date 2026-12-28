import ZeilbergerUnfairBet.Exact.Cross

/-!
# In each class, the words that end with the letter of the constant word are worse
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l i : ℕ} {A B A' : ℕ → Fin q} {c : Fin q}

/-- The main term as an integral on the line. -/
theorem gap_kk (hq : 2 ≤ q) (hl1 : Large q l) (hAB : ∃ i < l, A i ≠ B i) (hE : 1 / 4 ≤ eW l A B) (hg : 0 ≤ gW l A B) {x : ℝ} (hx0 : 0 < x) :
    (gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) : ℂ) = Lc fun τ => Complex.exp (-(x * kk l A B τ)) - 1 := by
  have hker := kk_ker hq hl1 hAB hE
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
  rw [hgap, hfun]

theorem Cls.w_bounds (hq : 2 ≤ q) (h : Cls l i A c) (hB : ∀ i < l, B i = c) (hl : 2 * i + 1 < l) (hc : A (l - 1) = c) :
    c0 q l ≤ vv l A A ∧ vv l A A ≤ i * (q:ℝ) ^ i * c0 q l := by
  classical
  obtain ⟨y0, y1⟩ := inv_bounds hq
  have h0 : (q:ℝ) ≠ 0 := by have := NeZero.ne q; exact_mod_cast this
  constructor
  · rw [← (h.values hq hB (by omega)).2.2.1, vv]
    have h1 : 0 < l - 1 ∧ Shift l A B (l - 1) := ⟨by omega, fun k hk => by
      obtain rfl : k = 0 := by omega
      rw [zero_add, hc, hB _ (by omega)]⟩
    have := Finset.single_le_sum (f := fun s => if 0 < s ∧ Shift l A B s then ((q:ℝ)⁻¹) ^ s else 0) (fun s _ => by split_ifs <;> positivity)
      (Finset.mem_range.2 (show l - 1 < l by omega))
    rw [if_pos h1] at this
    exact (pow_le_pow_of_le_one y0.le (by linarith) (by omega)).trans this
  · have e : (q:ℝ) ^ i * c0 q l = ((q:ℝ)⁻¹) ^ (l - i) := by
      have : ((q:ℝ)⁻¹) ^ l = ((q:ℝ)⁻¹) ^ (l - i) * ((q:ℝ)⁻¹) ^ i := by rw [← pow_add]; congr 1; omega
      rw [c0, this, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h0, one_pow, mul_one]
    rw [mul_assoc, e, vv, ← Finset.sum_filter]
    have hsub : (Finset.range l).filter (fun s => 0 < s ∧ Shift l A A s) ⊆ Finset.Ico (l - i) l := fun s hs => by
      rw [Finset.mem_filter, Finset.mem_range] at hs
      exact Finset.mem_Ico.2 ⟨h.AA hs.2.1 hs.1 hs.2.2, hs.1⟩
    refine (Finset.sum_le_card_nsmul _ _ (((q:ℝ)⁻¹) ^ (l - i)) fun s hs => ?_).trans ?_
    · exact pow_le_pow_of_le_one y0.le (by linarith) (Finset.mem_Ico.1 (hsub hs)).1
    · rw [nsmul_eq_mul]
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico, show l - (l - i) = i by omega] at this
      have : ((Finset.filter (fun s => 0 < s ∧ Shift l A A s) (Finset.range l)).card : ℝ) ≤ i := by exact_mod_cast this
      gcongr

theorem Cls.close (hq : 2 ≤ q) (h : Cls l i A c) (h' : Wn l i A' c) (hB : ∀ i < l, B i = c) (hl : 2 * i + 1 < l) :
    Close l A B A' B (vv l A A) l := by
  obtain ⟨v1, v2, v3, -⟩ := h.values hq hB (by omega)
  obtain ⟨u1, u2, u3, u4, d1, d2, d3, d4⟩ := h'.values hq hB (by omega)
  have hw := vv_nonneg l A A
  have hP : ∀ s, 0 < s → s < l → (Shift l B A s ↔ Shift l B A' s) := fun s _ hs => by rw [h.BA hB hs, h'.1.BA hB hs]
  refine ⟨hw, by exact_mod_cast (by omega : 1 ≤ l), ?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rw [u4, Complex.ofReal_zero, sub_zero, Complex.norm_real, Real.norm_of_nonneg hw]
  · rw [vv_congr hP, sub_self, norm_zero]; exact hw
  · rw [u3, v3, Complex.ofReal_zero, sub_zero, Complex.norm_real, Real.norm_of_nonneg hw]
  · rw [d4, sub_zero]; exact dd_le l A A
  · rw [dd_congr hP, sub_self, norm_zero]; positivity
  · rw [d3, sub_zero, ← v3]; exact dd_le l A B

set_option maxHeartbeats 1000000 in
/-- The first term loses a multiple of the overlap `w`. -/
theorem main_loss (hq : 2 ≤ q) (hl1 : Large q l) (h : Cls l i A c) (h' : Wn l i A' c) (hB : ∀ i < l, B i = c) (hl : 2 * i + 1 < l)
    (hg : 0 ≤ gW l A B) {x Y : ℝ} (hx : 0 < x) (hY : 1 ≤ Y) (hxY : x ≤ Y) :
    gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) ≤ gap (gW l A' B) (Real.sqrt (tW l A' B)) (x * eW l A' B) -
      x * vv l A A * (Real.exp (-(2 * Y)) / 2200) + 10 ^ 18 * Y ^ 2 * vv l A A ^ 2 := by
  obtain ⟨v1, v2, v3, -⟩ := h.values hq hB (by omega)
  obtain ⟨g', t', e', k', -⟩ := h'.kk hq hB (by omega)
  obtain ⟨E1, E2⟩ := En_bd hq i
  have hh1 := Gl_lt_one hq l
  have hP := vv_nonneg l B A
  have eA : eW l A B = En q i := by rw [eW, v1, v2, v3]; ring
  have hAB : ∃ i < l, A i ≠ B i := ⟨l - i - 1, by omega, by rw [hB _ (by omega)]; exact h.2.2⟩
  have hAB' : ∃ i < l, A' i ≠ B i := ⟨l - 1, by omega, by rw [hB _ (by omega)]; exact h'.2⟩
  have hh0 : 0 ≤ Gl q l := by rw [← v1]; exact vv_nonneg l B B
  have cl := h.close hq h' hB hl
  have dk := cl.kk hq hl1 hAB hAB' (by rw [eA]; exact E1) (by rw [e']; exact E1)
  have m1 := gap_kk hq hl1 hAB (by rw [eA]; linarith) hg hx
  have m2 := gap_kk hq hl1 hAB' (by rw [e']; linarith) (by rw [g']; exact hh0) hx
  have kA := kk_ker hq hl1 hAB (by rw [eA]; linarith)
  have kA' := kk_ker hq hl1 hAB' (by rw [e']; linarith)
  have xx : ‖(x:ℂ)‖ ≤ Y := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; exact hxY
  set w := vv l A A with hw
  have hw0 : 0 ≤ w := vv_nonneg l A A
  have dx : Dec (fun τ => x * kk l A B τ - x * kk l A' B τ) (Y * (10 ^ 8 * w)) := by
    have := (dk.smul (x:ℂ)).mono (mul_le_mul_of_nonneg_right xx (by positivity))
    simpa only [mul_sub] using this
  have m3 := Lc_main_second kA' kA hx.le hx.le dx
  rw [← m1, ← m2] at m3
  set σ := En q i - 1 with hσ
  have hσ0 : 0 ≤ σ := by linarith
  have hσh : σ ≤ Gl q l := by rw [v2] at hP; linarith
  set H := Gl q l
  -- the remainder
  have dr : Dec (fun τ => (kk l A B τ - kk l A' B τ) * ((hp (-τ) + σ) * k0 H τ)) (10 ^ 8 * w * 6) := by
    refine dk.mul ((((continuous_hp.comp continuous_neg).add continuous_const)).mul (d_k hh0).cont) fun τ => ?_
    have ha := hp_pos τ
    have h1 : ‖hp (-τ) + σ‖ ≤ ‖hp τ‖ + 1 := norm_add_bd (norm_hp_neg τ).le (by rw [Complex.norm_real, Real.norm_of_nonneg hσ0]; linarith)
    refine (norm_mul_bd h1 ((d_k hh0).bd τ)).trans ?_
    have h2 := inv_a τ
    have : (‖hp τ‖ + 1) * (1 / ‖hp τ‖ ^ 2) = ‖hp τ‖⁻¹ + ‖hp τ‖⁻¹ * ‖hp τ‖⁻¹ := by field_simp
    rw [this]
    have h3 : 0 < ‖hp τ‖⁻¹ := inv_pos.2 ha
    nlinarith
  have kid : ∀ τ, kk l A B τ - kk l A' B τ = -(w * En q i) * ((hp (-τ) + σ) * (k0 H τ * k0 H τ)) -
      w * ((kk l A B τ - kk l A' B τ) * ((hp (-τ) + σ) * k0 H τ)) := by
    intro τ
    have n1 := Hv_ne hq hl1 hAB τ
    have n2 := norm_pos_iff.1 (hp_pos τ)
    have n3 := beta_ne hh0 τ
    have e1 : Hv l A B τ = hp τ * (hp (-τ) + H) + w * (hp (-τ) + σ) := by
      rw [Hv, v1, v2, v3, hσ]; push_cast; ring
    have e2 : kk l A B τ * (hp τ * (hp (-τ) + H) + w * (hp (-τ) + σ)) = En q i := by rw [← e1, kk, eA, div_mul_cancel₀ _ n1]
    have e3 : k0 H τ * (hp τ * (hp (-τ) + H)) = 1 := by rw [k0, mm]; field_simp
    rw [k' τ]
    generalize kk l A B τ = K at e2 ⊢
    generalize k0 H τ = k at e3 ⊢
    linear_combination k * e2 - K * e3
  have hy0 : 0 ≤ x * En q i := by positivity
  have s1 := sign_tail (σ := σ) hh0 hh1 hy0 hσ0 hσh
  -- the main part has decay
  have dm1 : ∃ C, Dec (fun τ => (hp (-τ) + σ) * (k0 H τ * k0 H τ)) C := by
    refine ⟨1 * 6, ?_⟩
    have := (d_k hh0).mul (g := fun τ => (hp (-τ) + σ) * k0 H τ) (((continuous_hp.comp continuous_neg).add continuous_const).mul (d_k hh0).cont) (M := 6) fun τ => by
      have ha := hp_pos τ
      have h1 : ‖hp (-τ) + σ‖ ≤ ‖hp τ‖ + 1 := norm_add_bd (norm_hp_neg τ).le (by rw [Complex.norm_real, Real.norm_of_nonneg hσ0]; linarith)
      refine (norm_mul_bd h1 ((d_k hh0).bd τ)).trans ?_
      have h2 := inv_a τ
      have : (‖hp τ‖ + 1) * (1 / ‖hp τ‖ ^ 2) = ‖hp τ‖⁻¹ + ‖hp τ‖⁻¹ * ‖hp τ‖⁻¹ := by field_simp
      rw [this]
      have h3 : 0 < ‖hp τ‖⁻¹ := inv_pos.2 ha
      nlinarith
    have e : (fun τ => (hp (-τ) + σ) * (k0 H τ * k0 H τ)) = fun τ => k0 H τ * ((hp (-τ) + σ) * k0 H τ) := by funext τ; ring
    rw [e]; exact this
  obtain ⟨C, dm⟩ := dm1
  have de := kA'.dec_exp dm hx.le
  have dre := kA'.dec_exp dr hx.le
  have hsplit : (Lc fun τ => (x * kk l A B τ - x * kk l A' B τ) * Complex.exp (-(x * kk l A' B τ))) =
      -(x * w * En q i : ℝ) * (Lc fun τ => (hp (-τ) + σ) * (k0 H τ * k0 H τ) * Complex.exp (-(x * kk l A' B τ))) -
        (x * w : ℝ) * Lc fun τ => (kk l A B τ - kk l A' B τ) * ((hp (-τ) + σ) * k0 H τ) * Complex.exp (-(x * kk l A' B τ)) := by
    rw [← Lc_smul, ← Lc_smul, ← Lc_sub (de.smul _) (dre.smul _)]
    congr 1; funext τ
    have k := kid τ
    generalize Complex.exp (-(x * kk l A' B τ)) = z
    generalize (kk l A B τ - kk l A' B τ) * ((hp (-τ) + σ) * k0 H τ) = z' at k ⊢
    rw [← mul_sub, k]
    push_cast; ring
  have hexp : (fun τ => (hp (-τ) + σ) * (k0 H τ * k0 H τ) * Complex.exp (-(x * kk l A' B τ))) =
      fun τ => (hp (-τ) + σ) * (k0 H τ * k0 H τ) * Complex.exp (-((x * En q i : ℝ) * k0 H τ)) := by
    funext τ; rw [k' τ]; push_cast; rw [mul_assoc (x:ℂ)]
  rw [hexp] at hsplit
  set Z := Lc fun τ => (hp (-τ) + σ) * (k0 H τ * k0 H τ) * Complex.exp (-((x * En q i : ℝ) * k0 H τ))
  have nr := dre.norm_Lc
  set Z' := Lc fun τ => (kk l A B τ - kk l A' B τ) * ((hp (-τ) + σ) * k0 H τ) * Complex.exp (-(x * kk l A' B τ))
  have m4 := (Complex.abs_re_le_norm _).trans m3
  rw [hsplit] at m4
  set a := gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B)
  set b := gap (gW l A' B) (Real.sqrt (tW l A' B)) (x * eW l A' B)
  have e : ((a:ℂ) - b + (-(x * w * En q i : ℝ) * Z - (x * w : ℝ) * Z')).re = a - b - x * w * En q i * Z.re - x * w * Z'.re := by
    rw [← Complex.ofReal_neg, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]; ring
  rw [e] at m4
  have m5 := (abs_le.1 m4).2
  have m6 := (le_abs_self _).trans ((Complex.abs_re_le_norm Z').trans nr)
  have hexp2 : Real.exp (-(2 * Y)) ≤ Real.exp (-(x * En q i)) := Real.exp_le_exp.2 (by nlinarith)
  have hxw : 0 ≤ x * w := by positivity
  have p1 : x * w * En q i * Z.re ≤ -(x * w * (Real.exp (-(2 * Y)) / 2200)) := by
    have hz : Z.re ≤ -(Real.exp (-(2 * Y)) / 2200) := s1.trans (by linarith)
    have hz2 : 0 < Real.exp (-(2 * Y)) := Real.exp_pos _
    calc _ = x * w * (En q i * Z.re) := by ring
      _ ≤ x * w * (-(Real.exp (-(2 * Y)) / 2200)) := by gcongr; nlinarith
      _ = _ := by ring
  have p2 : x * w * Z'.re ≤ Y ^ 2 * (24 * 10 ^ 8) * w ^ 2 := by
    calc _ ≤ x * w * (4 * (10 ^ 8 * w * 6)) := by gcongr
      _ ≤ Y * w * (4 * (10 ^ 8 * w * 6)) := by gcongr
      _ = Y * (24 * 10 ^ 8) * w ^ 2 := by ring
      _ ≤ _ := by gcongr; nlinarith
  have p3 : 16 * (Y * (10 ^ 8 * w)) ^ 2 = 16 * 10 ^ 16 * (Y ^ 2 * w ^ 2) := by ring
  rw [p3] at m5
  have p4 : 0 ≤ Y ^ 2 * w ^ 2 := by positivity
  linarith

/-- In each class, the words that end with the letter of the constant word lose. -/
theorem tail_loses (hq : 2 ≤ q) (i : ℕ) {α Y : ℝ} (hα : 0 < α) (hY : 1 ≤ Y) : ∀ᶠ l in atTop, ∀ A B A' : ℕ → Fin q, ∀ c,
    (∀ i < l, B i = c) → Cls l i A c → A (l - 1) = c → 0 ≤ gW l A B → Wn l i A' c → ∀ N : ℕ, α ≤ N * c0 q l → N * c0 q l ≤ Y →
      (dlt l A B N).re < (dlt l A' B N).re := by
  obtain ⟨D, hD, hmain⟩ := delta_second hq hY
  set κ := α * (Real.exp (-(2 * Y)) / 2200) with hκ
  have hκ0 : 0 < κ := by positivity
  filter_upwards [large2_ev hq, c0_small hq 1 (Y * 10 ^ 11) one_pos, eventually_gt_atTop (2 * i + 1),
    c0_small hq 0 (10 ^ 18 * Y ^ 2 * (i * (q:ℝ) ^ i)) (show 0 < κ / 4 by positivity), c0_small hq 2 (10 ^ 21 * Y ^ 2) (show 0 < κ / 4 by positivity),
    c0_small hq 4 (2 * (D * (1 / α + 1))) (show 0 < κ / 4 by positivity)] with l h1 h2 h3 s1 s2 s3 A B A' c hB hA hc hg hA' N hN hNY
  have hε := c0_pos (q := q) (l := l)
  obtain ⟨E1, E2⟩ := En_bd hq i
  obtain ⟨v1, v2, v3, -⟩ := hA.values hq hB (by omega)
  obtain ⟨g', t', e', k', -⟩ := hA'.kk hq hB (by omega)
  have eA : eW l A B = En q i := by rw [eW, v1, v2, v3]; ring
  have hAB : ∃ i < l, A i ≠ B i := ⟨l - i - 1, by omega, by rw [hB _ (by omega)]; exact hA.2.2⟩
  have hAB' : ∃ i < l, A' i ≠ B i := ⟨l - 1, by omega, by rw [hB _ (by omega)]; exact hA'.2⟩
  have hh0 : 0 ≤ Gl q l := by rw [← v1]; exact vv_nonneg l B B
  have hx0 : 0 < N * c0 q l := hα.trans_le hN
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hx0
    · exact h
  have hNR : (0:ℝ) < N := by exact_mod_cast hN0
  rw [pow_one] at h2
  have m1 := hmain l h1 (by linarith) A B hAB (by rw [eA]; linarith) hg N hN0 hNY
  have m2 := hmain l h1 (by linarith) A' B hAB' (by rw [e']; linarith) (by rw [g']; exact hh0) N hN0 hNY
  have m3 := main_loss hq h1.1 hA hA' hB h3 hg hx0 hY hNY
  have m4 := (hA.close hq hA' hB h3).S2 hq h1.1 hAB hAB' (by rw [eA]; exact E1) (by rw [e']; exact E1) hx0.le hY hNY
  obtain ⟨w1, w2⟩ := hA.w_bounds hq hB h3 hc
  set x := N * c0 q l with hx
  set ε := c0 q l
  set w := vv l A A
  have hw0 : 0 < w := hε.trans_le w1
  set L : ℝ := (l:ℝ) + 4 with hL
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hL1 : 1 ≤ L := by linarith
  have r1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans m1)).2
  have r2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans m2)).1
  have r3 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans m4)
  rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at r1 r2
  rw [Complex.sub_re] at r3
  have r4 := mul_le_mul_of_nonneg_left r3 hε.le
  have z1 : ε * L ^ 3 / N ≤ 1 / α * (ε ^ 2 * L ^ 4) := by
    rw [div_le_iff₀ hNR]
    have : 1 ≤ 1 / α * x := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hα]; linarith
    calc ε * L ^ 3 = 1 * (ε * L ^ 3) := by ring
      _ ≤ (1 / α * x) * (ε * L ^ 4) := by
          refine mul_le_mul this ?_ (by positivity) (by positivity)
          gcongr <;> norm_num
      _ = _ := by rw [hx]; ring
  have t1 : 2 * (D * (ε * L ^ 3 / N + ε ^ 2 * L ^ 4)) ≤ κ / 4 * w := by
    calc _ ≤ 2 * (D * (1 / α * (ε ^ 2 * L ^ 4) + ε ^ 2 * L ^ 4)) := by gcongr
      _ = 2 * (D * (1 / α + 1)) * (ε * L ^ 4) * ε := by ring
      _ ≤ κ / 4 * w := by gcongr
  have t2 : ε * (10 ^ 21 * Y ^ 2 * L * (l * w)) ≤ κ / 4 * w := by
    calc _ ≤ ε * (10 ^ 21 * Y ^ 2 * L * (L * w)) := by gcongr; linarith
      _ = 10 ^ 21 * Y ^ 2 * (ε * L ^ 2) * w := by ring
      _ ≤ _ := by gcongr
  have t3 : 10 ^ 18 * Y ^ 2 * w ^ 2 ≤ κ / 4 * w := by
    rw [pow_zero, mul_one] at s1
    calc _ = 10 ^ 18 * Y ^ 2 * w * w := by ring
      _ ≤ 10 ^ 18 * Y ^ 2 * (i * (q:ℝ) ^ i * ε) * w := by gcongr
      _ = 10 ^ 18 * Y ^ 2 * (i * (q:ℝ) ^ i) * ε * w := by ring
      _ ≤ _ := by gcongr
  have t4 : κ * w ≤ x * w * (Real.exp (-(2 * Y)) / 2200) := by
    have : 0 ≤ w * (Real.exp (-(2 * Y)) / 2200) := by positivity
    rw [hκ]; nlinarith
  have t5 : 0 < κ * w := by positivity
  linarith

end LittExact
