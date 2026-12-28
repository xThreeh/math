import ZeilbergerUnfairBet.Fixed.Variance
import ZeilbergerUnfairBet.Fixed.FreeWords

/-!
# The bias against its main term, for two fixed words
-/

open Finset Function LittThreshold Filter

namespace LittFixed

set_option linter.unusedSectionVars false

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q}

theorem mul_pow_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (k : ℕ) : (k + 1) * r ^ k ≤ 1 / (1 - r) := by
  have h2 : ∑ i ∈ range (k + 1), r ^ k ≤ ∑ i ∈ range (k + 1), r ^ i :=
    sum_le_sum fun i hi => pow_le_pow_of_le_one h0 h1.le (by have := mem_range.1 hi; omega)
  rw [sum_const, card_range, nsmul_eq_mul, geom_sum_eq h1.ne] at h2
  push_cast at h2
  refine h2.trans ?_
  rw [← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 (k + 1)]) (by linarith)

theorem chi_le_one (τ : ℝ) (n : ℕ) : ‖chi l A B (pt τ) n‖ ≤ 1 :=
  av_norm n fun x => by rw [norm_zpow, norm_pt, one_zpow]

theorem pt_continuous : Continuous pt := by
  have h1 : Continuous fun τ : ℝ => 2 * Complex.I * (τ:ℂ) := continuous_const.mul Complex.continuous_ofReal
  refine (h1.sub continuous_const).div (h1.add continuous_const) fun τ h => ?_
  have := congrArg Complex.re h
  simp at this

theorem mid_const {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {m l j n : ℕ} (hm : 0 < m) (hn : n = l + j) {x : ℝ} (hx : 0 ≤ x)
    (h : x ≤ r ^ (j / m)) : n * x ≤ (l + m) * (1 / (1 - r)) := by
  have h3 : (n : ℝ) ≤ (l + m) * ((j / m : ℕ) + 1) := by
    have h4 : j < m * (j / m + 1) := Nat.lt_mul_div_succ j hm
    have h5 : n ≤ (l + m) * (j / m + 1) := by nlinarith [Nat.zero_le (l * (j / m))]
    exact_mod_cast h5
  calc _ ≤ (l + m) * ((j / m : ℕ) + 1) * r ^ (j / m) := mul_le_mul h3 h hx (by positivity)
    _ = (l + m) * (((j / m : ℕ) + 1) * r ^ (j / m)) := by ring
    _ ≤ (l + m) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (mul_pow_le hr0 hr1 _) (by positivity)

theorem chi_mid (hl : 0 < l) (hAB : res l A ≠ res l B)
    (hd : ∃ d : Fin q, (fun _ => d) ≠ res l A ∧ (fun _ => d) ≠ res l B) (hF : Free (res l A) (res l B)) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, |τ| ≤ R → ∀ n : ℕ, n * ‖chi l A B (pt τ) n‖ ≤ K := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hK : IsCompact (pt '' Set.Icc (-R) R) := isCompact_Icc.image pt_continuous
  obtain ⟨m, r, hm, hr0, hr1, h⟩ := uniform_decay hq hl hAB hd hF hK (by
    rintro _ ⟨τ, _, rfl⟩
    refine ⟨norm_pt τ, fun h => ?_⟩
    have := one_sub_pt τ
    rw [h, sub_self, zero_mul] at this
    exact zero_ne_one this)
  have h1r : 0 < 1 - r := by linarith
  refine ⟨l + (l + m) * (1 / (1 - r)), by positivity, fun τ hτ n => ?_⟩
  have hlm : (0:ℝ) ≤ (l + m) * (1 / (1 - r)) := by positivity
  rcases lt_or_ge n l with hn | hn
  · have h1 : (n:ℝ) ≤ l := by exact_mod_cast hn.le
    have := chi_le_one (l := l) (A := A) (B := B) τ n
    nlinarith [norm_nonneg (chi l A B (pt τ) n), (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h2 : ‖chi l A B (pt τ) (l + j)‖ ≤ r ^ (j / m) :=
      (chi_step (norm_pt τ) j).trans ((pow_anti hq (norm_pt τ) (Nat.mul_div_le j m)).trans
        (h _ ⟨τ, abs_le.1 hτ, rfl⟩ _))
    have h3 := mid_const (l := l) (n := l + j) hr0 hr1 hm rfl (norm_nonneg _) h2
    have h4 : (0:ℝ) ≤ l := Nat.cast_nonneg l
    linarith

theorem main_mid (hq : 2 ≤ q) (hE : 0 < eW l A B) (hT : gW l A B ^ 2 < tW l A B) {n0 : ℝ} (hn0 : 1 ≤ n0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, ‖hp τ‖ ≤ n0 → ∀ n : ℕ, n * ‖((1 + KK l A B τ)⁻¹) ^ (n + 1)‖ ≤ 1 / δ := by
  have hc := c0_pos (q := q) (l := l)
  have hρ : 1 ≤ wt q := by linarith [one_le_wt hq]
  have hκ : 0 < (tW l A B - gW l A B ^ 2) / 4 := by linarith
  set κ := (tW l A B - gW l A B ^ 2) / 4 with hκd
  refine ⟨c0 q l * (eW l A B * (κ / (85 * n0 ^ 2) ^ 2)), by positivity, fun τ hτ n => ?_⟩
  set δ := c0 q l * (eW l A B * (κ / (85 * n0 ^ 2) ^ 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 : κ ≤ (DD (gW l A B) (tW l A B) τ).re := by
    rw [DD_re]; simp only [Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [sq_nonneg τ]
  have h2 : ‖DD (gW l A B) (tW l A B) τ‖ ≤ 85 * n0 ^ 2 := by
    rw [← ev_HS hq]
    refine ((HS_W τ).norm_ev hρ).trans ?_
    gcongr
  have h3 : 0 < Complex.normSq (DD (gW l A B) (tW l A B) τ) := Complex.normSq_pos.2 fun h => by
    rw [h] at h1; simp at h1; linarith
  have h4 : δ ≤ (KK l A B τ).re := by
    rw [KK, ev_ES hq, ev_HS hq, Complex.re_ofReal_mul, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, hδ]
    have h5 : Complex.normSq (DD (gW l A B) (tW l A B) τ) ≤ (85 * n0 ^ 2) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div₀ (hκ.le.trans h1) h1 h3 h5) hE.le) hc.le
  have h5 : 1 + δ ≤ ‖1 + KK l A B τ‖ :=
    (show 1 + δ ≤ (1 + KK l A B τ).re by simp; exact h4).trans (Complex.re_le_norm _)
  have h6 : 1 + n * δ ≤ ‖1 + KK l A B τ‖ ^ (n + 1) := by
    refine (one_add_mul_le_pow (by linarith) n).trans ?_
    refine (pow_le_pow_left₀ (by linarith) h5 n).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have h7 : (0:ℝ) ≤ n * δ := by positivity
  rw [norm_pow, norm_inv, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hδ0]
  linarith

/-- The bias of two fixed words is its main term up to `K / N`. -/
theorem delta_fixed (hq : 2 ≤ q) (hl : 0 < l) (hAB : ∃ i < l, A i ≠ B i)
    (hd : ∃ d : Fin q, (fun _ => d) ≠ res l A ∧ (fun _ => d) ≠ res l B) (hg : 0 < gW l A B) :
    ∃ K : ℝ, ∀ N : ℕ, 0 < N →
      ‖dlt l A B N - gap (gW l A B) (Real.sqrt (tW l A B)) (N * (c0 q l * eW l A B))‖ ≤ K / N := by
  have hc := c0_pos (q := q) (l := l)
  have hE := eW_pos hl hAB hg.ne'
  have hT := gap_pos hl hAB hg.ne'
  have hF : Free (res l A) (res l B) := free_of_pos hq hAB hE (ev_ES hq)
  have hne : res l A ≠ res l B := by
    obtain ⟨i, hi, h⟩ := hAB
    exact fun h1 => h (congrFun h1 ⟨i, hi⟩)
  obtain ⟨n0, K1, hK1, hfar⟩ := error_far hq hAB hE (ev_ES hq)
  set R := max n0 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  obtain ⟨K2, hK2, hchi⟩ := chi_mid hl hne hd hF R
  obtain ⟨δ, hδ, hmain⟩ := main_mid (A := A) (B := B) hq hE hT hR1
  refine ⟨(K1 + (2 * K2 + 2 * (1 / δ)) * R) + 4, fun N hN => ?_⟩
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hpar : Par (gW l A B) (tW l A B) (c0 q l * eW l A B) := by
    refine ⟨hg.le, ?_, hT, mul_pos hc hE⟩
    have h1 := (vv_le l B B).trans_lt (Gl_lt_one hq l)
    have h2 := vv_nonneg l A A
    rw [gW]; linarith
  refine delta_gap_of hq hpar (by positivity) hN fun τ => ?_
  have hn : 0 < ‖hp τ‖ := norm_pos_iff.2 (hp_ne τ)
  rcases le_total n0 ‖hp τ‖ with h | h
  · refine ((hfar τ h).2 N hN).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ (2 * K2 + 2 * (1 / δ)) * R := by positivity
    linarith
  · have h' : ‖hp τ‖ ≤ R := h.trans (le_max_left _ _)
    have a1 := hchi τ ((abs_le_hp τ).trans h') N
    have a2 := hchi (-τ) ((abs_le_hp (-τ)).trans (by rw [norm_hp_neg]; exact h')) N
    have a3 := hmain τ h' N
    have a4 := hmain (-τ) (by rw [norm_hp_neg]; exact h') N
    rw [le_div_iff₀ (by positivity)]
    have b1 : ∀ a b c d : ℂ, ‖(a - b) - (c - d)‖ ≤ ‖a‖ + ‖b‖ + (‖c‖ + ‖d‖) := fun a b c d =>
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
    have b2 := mul_le_mul_of_nonneg_right (b1 (chi l A B (pt τ) N) (chi l A B (pt (-τ)) N)
      (((1 + KK l A B τ)⁻¹) ^ (N + 1)) (((1 + KK l A B (-τ))⁻¹) ^ (N + 1))) hNR.le
    have b3 : ‖(chi l A B (pt τ) N - chi l A B (pt (-τ)) N) -
      (((1 + KK l A B τ)⁻¹) ^ (N + 1) - ((1 + KK l A B (-τ))⁻¹) ^ (N + 1))‖ * N ≤ 2 * K2 + 2 * (1 / δ) :=
      b2.trans (by linarith)
    calc _ = _ * N * ‖hp τ‖ := by ring
      _ ≤ (2 * K2 + 2 * (1 / δ)) * R := mul_le_mul b3 h' hn.le (by positivity)
      _ ≤ _ := by linarith

end LittFixed
