import ZeilbergerUnfairBet.Threshold.MainB
import ZeilbergerUnfairBet.Threshold.Error

/-!
# The difference of the probabilities is close to `gap`, uniformly in the words
-/

open MeasureTheory Set Filter Topology

namespace LittThreshold

set_option linter.unusedSectionVars false

/-- Powers against exponentials. -/
theorem pow_sub_exp {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 0 < N) :
    |((1 + x)⁻¹) ^ (N + 1) - Real.exp (-(N * x))| ≤ 4 / N := by
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have h1x : 0 < 1 + x := by linarith
  have a0 : 0 ≤ (1 + x)⁻¹ := (inv_pos.2 h1x).le
  have a1 : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have b1 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ h1x (by linarith [Real.add_one_le_exp x])
  have e1 : Real.exp (-(N * x)) = Real.exp (-x) ^ N := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [abs_le]
  constructor
  · -- the power is at least `exp (-(N + 1) x)`
    have h2 : Real.exp (-x) ^ (N + 1) ≤ ((1 + x)⁻¹) ^ (N + 1) := pow_le_pow_left₀ (Real.exp_pos _).le b1 _
    have h3 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h4 : N * x * Real.exp (-x) ^ N ≤ 1 := by
      rw [← e1, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (N * x)]
    have h5 : 0 < Real.exp (-x) ^ N := by positivity
    have h6 : x * Real.exp (-x) ^ N ≤ 4 / N := by
      rw [le_div_iff₀ hNR]; nlinarith
    rw [e1]
    have h7 : Real.exp (-x) ^ N - Real.exp (-x) ^ (N + 1) ≤ x * Real.exp (-x) ^ N := by
      rw [pow_succ]; nlinarith
    linarith
  · have h2 : ((1 + x)⁻¹) ^ (N + 1) ≤ ((1 + x)⁻¹) ^ N := pow_le_pow_of_le_one a0 a1 (Nat.le_succ N)
    refine (sub_le_sub_right h2 _).trans ?_
    rcases Nat.lt_or_ge N 2 with h | h
    · have : N = 1 := by omega
      subst this
      have := Real.exp_pos (-((1:ℕ) * x))
      norm_num at this ⊢; linarith
    · rw [e1]
      have key : ∀ k : ℕ, ((1 + x)⁻¹) ^ k - Real.exp (-x) ^ k ≤ k * (x ^ 2 * ((1 + x)⁻¹) ^ k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have h3 : (1 + x)⁻¹ - Real.exp (-x) ≤ x ^ 2 * (1 + x)⁻¹ := by
            have h4 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
            have h5 : (1 + x)⁻¹ - (1 - x) = x ^ 2 * (1 + x)⁻¹ := by field_simp; ring
            linarith
          have h6 : 0 ≤ ((1 + x)⁻¹) ^ k := pow_nonneg a0 k
          have e2 : ((1 + x)⁻¹) ^ (k + 1) - Real.exp (-x) ^ (k + 1) =
              ((1 + x)⁻¹) ^ k * ((1 + x)⁻¹ - Real.exp (-x)) + Real.exp (-x) * (((1 + x)⁻¹) ^ k - Real.exp (-x) ^ k) := by ring
          rw [e2]
          have h7 : Real.exp (-x) * (((1 + x)⁻¹) ^ k - Real.exp (-x) ^ k) ≤ (1 + x)⁻¹ * (k * (x ^ 2 * ((1 + x)⁻¹) ^ k)) :=
            mul_le_mul b1 ih (sub_nonneg.2 (pow_le_pow_left₀ (Real.exp_pos _).le b1 k)) a0
          have h8 := mul_le_mul_of_nonneg_left h3 h6
          push_cast
          rw [pow_succ ((1 + x)⁻¹) k]
          linarith
      refine (key N).trans ?_
      -- `(1 + x) ^ N ≥ N (N - 1) / 2 x ^ 2`
      have h9 : (N * (N - 1) / 2 : ℝ) * x ^ 2 ≤ (1 + x) ^ N := by
        clear key e1 h2 hN hNR
        induction N, h using Nat.le_induction with
        | base => norm_num; nlinarith
        | succ k hk ih =>
          have h10 := one_add_mul_le_pow (show (-2:ℝ) ≤ x by linarith) k
          have hk0 : (0:ℝ) ≤ k := by positivity
          rw [pow_succ (1 + x) k]
          push_cast
          nlinarith [mul_nonneg hk0 hx, mul_le_mul_of_nonneg_left h10 hx]
      have h11 : (2:ℝ) ≤ N := by exact_mod_cast h
      rw [inv_pow, ← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (by positivity) hNR]
      have h12 : (N:ℝ) * (N * x ^ 2) ≤ 4 * ((N * (N - 1) / 2 : ℝ) * x ^ 2) := by nlinarith [sq_nonneg x, mul_nonneg hNR.le (sq_nonneg x)]
      nlinarith

theorem disc_gap {g T2 s : ℝ} (hT : 0 < T2) (hs : 0 ≤ s) {N : ℕ} (hN : 0 < N) :
    |disc g T2 s N - gap g (Real.sqrt T2) (N * s)| ≤ 4 / N := by
  have hTs : Real.sqrt T2 ^ 2 = T2 := Real.sq_sqrt hT.le
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have pint : ∀ c : ℝ, Integrable (fun u : ℝ => ((1 + 4 * s / (T2 + c ^ 2 * u ^ 2))⁻¹) ^ (N + 1)) cauchy := by
    intro c
    refine kernel_integrable (by fun_prop) (C := 1) fun u => ?_
    have h1 : (1:ℝ) ≤ 1 + 4 * s / (T2 + c ^ 2 * u ^ 2) := le_add_of_nonneg_right (by positivity)
    have h3 : 0 ≤ (1 + 4 * s / (T2 + c ^ 2 * u ^ 2))⁻¹ := inv_nonneg.2 (by linarith)
    rw [abs_of_nonneg (pow_nonneg h3 _)]
    exact pow_le_one₀ h3 (inv_le_one_of_one_le₀ h1)
  have eint : ∀ c : ℝ, Integrable (fun u : ℝ => Real.exp (-(N * s * (4 / (Real.sqrt T2 ^ 2 + c ^ 2 * u ^ 2))))) cauchy :=
    fun c => exp_integrable (Real.sqrt_pos.2 hT) (by positivity)
  have hd : ∀ c : ℝ, |(∫ u, ((1 + 4 * s / (T2 + c ^ 2 * u ^ 2))⁻¹) ^ (N + 1) ∂cauchy) -
      ∫ u, Real.exp (-(N * s * (4 / (Real.sqrt T2 ^ 2 + c ^ 2 * u ^ 2)))) ∂cauchy| ≤ Real.pi * (4 / N) := by
    intro c
    rw [← integral_sub (pint c) (eint c), ← integral_cauchy_const (4 / N), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, hTs]
    have := pow_sub_exp (x := 4 * s / (T2 + c ^ 2 * u ^ 2)) (by positivity) hN
    convert this using 4
    ring
  have h1 := hd (1 + g)
  have h2 := hd (1 - g)
  rw [disc, gap, integral_sub (pint _) (pint _), integral_sub (eint _) (eint _), ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  rw [abs_le] at h1 h2
  have h3 : |(∫ u, ((1 + 4 * s / (T2 + (1 + g) ^ 2 * u ^ 2))⁻¹) ^ (N + 1) ∂cauchy) -
      (∫ u, ((1 + 4 * s / (T2 + (1 - g) ^ 2 * u ^ 2))⁻¹) ^ (N + 1) ∂cauchy) -
      ((∫ u, Real.exp (-(N * s * (4 / (Real.sqrt T2 ^ 2 + (1 + g) ^ 2 * u ^ 2)))) ∂cauchy) -
        ∫ u, Real.exp (-(N * s * (4 / (Real.sqrt T2 ^ 2 + (1 - g) ^ 2 * u ^ 2)))) ∂cauchy)| ≤ 2 * (Real.pi * (4 / N)) := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  calc _ ≤ (2 * Real.pi)⁻¹ * (2 * (Real.pi * (4 / N))) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by have := Real.pi_pos; field_simp

variable {q : ℕ} [NeZero q]

open Classical in
/-- The value at `1 / q` of the overlaps of `u` with `v`. -/
noncomputable def vv (l : ℕ) (u v : ℕ → Fin q) : ℝ :=
  ∑ s ∈ Finset.range l, if 0 < s ∧ Shift l u v s then ((q:ℝ)⁻¹) ^ s else 0

open Classical in
theorem ev_ov (l : ℕ) (u v : ℕ → Fin q) : ev (ov l u v) = vv l u v := by
  rw [ev, tsum_eq_sum (s := Finset.range l), vv, Complex.ofReal_sum]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have := Finset.mem_range.1 hs
    simp only [ov, PowerSeries.coeff_mk]
    by_cases h : 0 < s ∧ Shift l u v s
    · rw [if_pos ⟨⟨h.1, this⟩, h.2⟩, if_pos h]; push_cast; rfl
    · rw [if_neg fun h' => h ⟨h'.1.1, h'.2⟩, if_neg h]; simp
  · intro s hs
    simp only [ov, PowerSeries.coeff_mk]
    rw [if_neg]
    exact fun h => hs (Finset.mem_range.2 h.1.2)

theorem vv_nonneg (l : ℕ) (u v : ℕ → Fin q) : 0 ≤ vv l u v := by
  classical
  exact Finset.sum_nonneg fun s _ => by split_ifs <;> positivity

/-- `1 / q + … + 1 / q ^ (l - 1)`. -/
noncomputable def Gl (q l : ℕ) : ℝ := ∑ s ∈ Finset.range l, if 0 < s then ((q:ℝ)⁻¹) ^ s else 0

theorem vv_le (l : ℕ) (u v : ℕ → Fin q) : vv l u v ≤ Gl q l := by
  classical
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h : 0 < s
  · rw [if_pos h]; split_ifs
    · exact le_rfl
    · positivity
  · simp [h]

theorem Gl_eq (hq : 2 ≤ q) (k : ℕ) : Gl q (k + 1) = (1 - ((q:ℝ)⁻¹) ^ k) / (q - 1) := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q:ℝ) - 1 ≠ 0 := by linarith
  have h0 : (q:ℝ) ≠ 0 := by linarith
  induction k with
  | zero => simp [Gl]
  | succ k ih =>
    have : Gl q (k + 1 + 1) = Gl q (k + 1) + ((q:ℝ)⁻¹) ^ (k + 1) := by
      rw [Gl, Finset.sum_range_succ, if_pos (Nat.succ_pos k)]; rfl
    rw [this, ih, pow_succ]; field_simp; ring

theorem Gl_lt (hq : 2 ≤ q) (l : ℕ) : Gl q l < 1 / (q - 1) := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  cases l with
  | zero => simp only [Gl, Finset.range_zero, Finset.sum_empty]; exact one_div_pos.2 (by linarith)
  | succ k =>
    rw [Gl_eq hq]
    refine div_lt_div_of_pos_right ?_ (by linarith)
    have : 0 < ((q:ℝ)⁻¹) ^ k := by positivity
    linarith

theorem Gl_lt_one (hq : 2 ≤ q) (l : ℕ) : Gl q l < 1 := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  exact (Gl_lt hq l).trans_le (by rw [div_le_one (by linarith)]; linarith)

/-- `V - U`. -/
noncomputable def gW (l : ℕ) (A B : ℕ → Fin q) : ℝ := vv l B B - vv l A A

/-- `(1 + U + V) ^ 2 - 4 P Q`. -/
noncomputable def tW (l : ℕ) (A B : ℕ → Fin q) : ℝ := (1 + vv l A A + vv l B B) ^ 2 - 4 * (vv l B A * vv l A B)

/-- `1 + U + V - P - Q`. -/
noncomputable def eW (l : ℕ) (A B : ℕ → Fin q) : ℝ := 1 + vv l A A + vv l B B - vv l B A - vv l A B

variable {l : ℕ} {A B : ℕ → Fin q}

theorem ev_ES (hq : 2 ≤ q) : ev (ES l A B) = eW l A B := by
  have hw := wt_nonneg (q := q)
  have hρ : 1 ≤ wt q := by linarith [one_le_wt hq]
  have w1 := (W.one).add hw (ov_W (l := l) A A)
  have w2 := w1.add hw (ov_W (l := l) B B)
  have w3 := w2.sub hw (ov_W (l := l) B A)
  rw [ES, ev_sub hρ w3 (ov_W A B), ev_sub hρ w2 (ov_W B A), ev_add hρ w1 (ov_W B B), ev_add hρ W.one (ov_W A A),
    ev_one, ev_ov, ev_ov, ev_ov, ev_ov, eW]
  push_cast; ring

theorem ev_HS (hq : 2 ≤ q) (τ : ℝ) : ev (HS l A B τ) = DD (gW l A B) (tW l A B) τ := by
  have hw := wt_nonneg (q := q)
  have hρ : 1 ≤ wt q := by linarith [one_le_wt hq]
  have w1 := (W.C (ω := wt q) (hp τ)).add hw (ov_W (l := l) A A)
  have w2 := (W.C (ω := wt q) (hp (-τ))).add hw (ov_W (l := l) B B)
  rw [HS, ev_sub hρ (w1.mul hw w2) ((ov_W B A).mul hw (ov_W A B)), ev_mul hρ w1 w2, ev_mul hρ (ov_W B A) (ov_W A B),
    ev_add hρ (W.C _) (ov_W A A), ev_add hρ (W.C _) (ov_W B B), ev_C, ev_C, ev_ov, ev_ov, ev_ov, ev_ov, DD, gW, tW, hp, hp]
  push_cast
  linear_combination (-((τ:ℂ) ^ 2) - ((vv l B B : ℂ) - vv l A A) ^ 2 / 4 - τ * ((vv l B B : ℂ) - vv l A A) * 0) * Complex.I_sq

/-- The bias and its main term, from a bound for the characteristic function. -/
theorem delta_gap_of (hq : 2 ≤ q) (hpar : Par (gW l A B) (tW l A B) (c0 q l * eW l A B)) {K : ℝ} (hK0 : 0 ≤ K)
    {N : ℕ} (hN : 0 < N) (herr : ∀ τ : ℝ, ‖(chi l A B (pt τ) N - chi l A B (pt (-τ)) N) -
      (((1 + KK l A B τ)⁻¹) ^ (N + 1) - ((1 + KK l A B (-τ))⁻¹) ^ (N + 1))‖ ≤ K / (‖hp τ‖ * N)) :
    ‖dlt l A B N - gap (gW l A B) (Real.sqrt (tW l A B)) (N * (c0 q l * eW l A B))‖ ≤ (K + 4) / N := by
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  set g := gW l A B with hgd
  set T2 := tW l A B
  set s := c0 q l * eW l A B with hsd
  have hs := hpar.hs
  have hT : 0 < T2 := by have := hpar.hT; nlinarith [sq_nonneg g]
  have hK : ∀ τ : ℝ, ((1 + KK l A B τ)⁻¹) ^ (N + 1) = 1 - FF g T2 s N τ := by
    intro τ
    rw [FF, KK, ev_ES hq, ev_HS hq, hsd]; push_cast
    rw [mul_div_assoc]; ring
  obtain ⟨i1, e1⟩ := dlt_eq l A B N
  have i2 : Integrable fun τ : ℝ => FF g T2 s N τ * wgt τ := by
    have := prod_integrable hpar N (v := 0) le_rfl (by linarith [hpar.g0])
    simpa [ww_real] using this
  have w_odd : ∀ τ, wgt (-τ) = -wgt τ := fun τ => by simp [wgt, neg_div]
  have i3 : Integrable fun τ : ℝ => FF g T2 s N ((-τ : ℝ) : ℂ) * wgt τ := by
    refine i2.comp_neg.neg.congr (Eventually.of_forall fun τ => ?_)
    simp [w_odd]
  have e3 : ∫ τ : ℝ, FF g T2 s N ((-τ : ℝ) : ℂ) * wgt τ = -∫ τ : ℝ, FF g T2 s N τ * wgt τ := by
    rw [← integral_neg_eq_self (fun τ : ℝ => FF g T2 s N τ * wgt τ), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp [w_odd]
  have i4 : Integrable fun τ : ℝ => FF g T2 s N ((-τ : ℝ) : ℂ) * wgt τ - FF g T2 s N τ * wgt τ := i3.sub i2
  have e4 : ∫ τ : ℝ, (FF g T2 s N ((-τ : ℝ) : ℂ) * wgt τ - FF g T2 s N τ * wgt τ) = 2 * Real.pi * Complex.I * disc g T2 s N := by
    rw [integral_sub i3 i2, e3, main_integral hpar]; ring
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have h5 : ‖2 * Real.pi * Complex.I * (dlt l A B N - disc g T2 s N)‖ ≤ K / N * (2 * Real.pi) := by
    have hden : ∫ τ : ℝ, (τ ^ 2 + 1 / 4)⁻¹ = 2 * Real.pi := by
      have := integral_den
      simp_rw [← Complex.ofReal_inv] at this
      rw [integral_complex_ofReal] at this
      exact_mod_cast this
    rw [mul_sub, e1, ← e4, ← integral_sub i1 i4, ← hden, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_den.const_mul _) (Eventually.of_forall fun τ => ?_)
    have h6 := herr τ
    rw [hK, hK] at h6
    have h7 : (chi l A B (pt τ) N - chi l A B (pt (-τ)) N) * (wgt τ : ℂ) -
        (FF g T2 s N ((-τ : ℝ) : ℂ) * wgt τ - FF g T2 s N τ * wgt τ) =
        ((chi l A B (pt τ) N - chi l A B (pt (-τ)) N) - ((1 - FF g T2 s N τ) - (1 - FF g T2 s N ((-τ : ℝ) : ℂ)))) * wgt τ := by ring
    rw [h7, norm_mul, Complex.norm_real]
    have hn := half_le_norm_hp τ
    have hn0 : 0 < ‖hp τ‖ := by linarith
    have h8 : ‖wgt τ‖ ≤ 1 / ‖hp τ‖ := by
      rw [wgt, ← norm_hp_sq, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hn0]
      nlinarith [abs_le_hp τ]
    refine (mul_le_mul h6 h8 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [← norm_hp_sq]; field_simp
  have h9 : ‖dlt l A B N - disc g T2 s N‖ ≤ K / N := by
    rw [norm_mul] at h5
    have : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos hpi]
    rw [this, mul_comm] at h5
    exact le_of_mul_le_mul_right h5 (by positivity)
  have h10 := disc_gap (g := g) hT hs.le hN
  have h11 : ‖(disc g T2 s N : ℂ) - gap g (Real.sqrt T2) (N * s)‖ ≤ 4 / N := by
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact h10
  calc _ = ‖(dlt l A B N - disc g T2 s N) + ((disc g T2 s N : ℂ) - gap g (Real.sqrt T2) (N * s))‖ := by congr 1; ring
    _ ≤ K / N + 4 / N := (norm_add_le _ _).trans (add_le_add h9 h11)
    _ = _ := by rw [← add_div]

theorem delta_gap (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) (hE : 1 / 4 ≤ eW l A B)
    (hg : 0 ≤ gW l A B) {N : ℕ} (hN : 0 < N) :
    ‖dlt l A B N - gap (gW l A B) (Real.sqrt (tW l A B)) (N * (c0 q l * eW l A B))‖ ≤ 10 ^ 31 * (l + 4) / N := by
  have hc := c0_pos (q := q) (l := l)
  have hpar : Par (gW l A B) (tW l A B) (c0 q l * eW l A B) := by
    refine ⟨hg, ?_, ?_, mul_pos hc (by linarith)⟩
    · have h1 := (vv_le l B B).trans_lt (Gl_lt_one hq l)
      have h2 := vv_nonneg l A A
      rw [gW]; linarith
    · obtain ⟨_, _, _, h3⟩ := HS_inv hq hl.1 hAB 0
      rw [ev_HS hq, norm_hp_sq, DD_re] at h3
      simp at h3
      nlinarith
  refine (delta_gap_of hq hpar (by positivity) hN fun τ => error_bound hq hl hAB ⟨eW l A B, hE, ev_ES hq⟩ τ hN).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : (0:ℝ) ≤ l := by positivity
  nlinarith

end LittThreshold
