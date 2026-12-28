import ZeilbergerUnfairBet.Exact.Expand
import ZeilbergerUnfairBet.Exact.GapCont

/-!
# Integrals over the line `θ ↦ τ`
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

/-- `(π i)⁻¹ ∫ f(τ) τ / (τ ^ 2 + 1 / 4) dτ`. -/
noncomputable def Lc (f : ℝ → ℂ) : ℂ := (Real.pi * Complex.I)⁻¹ * ∫ τ, f τ * wgt τ

/-- A continuous function with `|f(τ)| ≤ C / (τ ^ 2 + 1 / 4)`. -/
structure Dec (f : ℝ → ℂ) (C : ℝ) : Prop where
  cont : Continuous f
  bd : ∀ τ, ‖f τ‖ ≤ C / ‖hp τ‖ ^ 2

variable {f g : ℝ → ℂ} {C D : ℝ}

theorem hp_pos (τ : ℝ) : 0 < ‖hp τ‖ := by linarith [half_le_norm_hp τ]

theorem inv_hp_sq (τ : ℝ) : 1 / ‖hp τ‖ ^ 2 ≤ 4 := by
  have := half_le_norm_hp τ
  rw [div_le_iff₀ (by have := hp_pos τ; positivity)]; nlinarith

theorem Dec.nonneg (h : Dec f C) : 0 ≤ C := by
  have h1 := (norm_nonneg _).trans (h.bd 0)
  have h2 := hp_pos 0
  by_contra h3
  exact absurd h1 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h3) (by positivity)))

theorem continuous_hp : Continuous hp := by unfold hp; fun_prop

theorem continuous_wgt : Continuous wgt := by
  unfold wgt
  exact Continuous.div continuous_id ((continuous_pow 2).add continuous_const) fun τ => (den_pos τ).ne'

theorem norm_wgt (τ : ℝ) : ‖wgt τ‖ ≤ 1 / ‖hp τ‖ := by
  have hn0 := hp_pos τ
  rw [wgt, ← norm_hp_sq, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hn0]
  nlinarith [abs_le_hp τ]

theorem Dec.mul_wgt (h : Dec f C) (τ : ℝ) : ‖f τ * wgt τ‖ ≤ 2 * C * (τ ^ 2 + 1 / 4)⁻¹ := by
  have hn0 := hp_pos τ
  have h1 : ‖wgt τ‖ ≤ 2 := (norm_wgt τ).trans (by
    rw [div_le_iff₀ hn0]; linarith [half_le_norm_hp τ])
  rw [norm_mul, Complex.norm_real, ← norm_hp_sq]
  calc _ ≤ C / ‖hp τ‖ ^ 2 * 2 := mul_le_mul (h.bd τ) h1 (norm_nonneg _) ((norm_nonneg _).trans (h.bd τ))
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem Dec.integrable (h : Dec f C) : Integrable fun τ => f τ * wgt τ :=
  (integrable_den.const_mul (2 * C)).mono' ((h.cont.mul (Complex.continuous_ofReal.comp continuous_wgt)).aestronglyMeasurable)
    (Eventually.of_forall h.mul_wgt)

theorem integral_den_real : ∫ τ : ℝ, (τ ^ 2 + 1 / 4)⁻¹ = 2 * Real.pi := by
  have := integral_den
  simp_rw [← Complex.ofReal_inv] at this
  rw [integral_complex_ofReal] at this
  exact_mod_cast this

theorem norm_pi_I : ‖(Real.pi * Complex.I : ℂ)⁻¹‖ = Real.pi⁻¹ := by
  rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

theorem Dec.norm_Lc (h : Dec f C) : ‖Lc f‖ ≤ 4 * C := by
  have hpi := Real.pi_pos
  have h1 : ‖∫ τ, f τ * wgt τ‖ ≤ 2 * C * (2 * Real.pi) := by
    rw [← integral_den_real, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (integrable_den.const_mul _) (Eventually.of_forall h.mul_wgt)
  rw [Lc, norm_mul, norm_pi_I]
  calc _ ≤ Real.pi⁻¹ * (2 * C * (2 * Real.pi)) := by gcongr
    _ = _ := by field_simp; ring

theorem Dec.add (h : Dec f C) (h' : Dec g D) : Dec (fun τ => f τ + g τ) (C + D) :=
  ⟨h.cont.add h'.cont, fun τ => (norm_add_le _ _).trans (by rw [add_div]; exact add_le_add (h.bd τ) (h'.bd τ))⟩

theorem Dec.sub (h : Dec f C) (h' : Dec g D) : Dec (fun τ => f τ - g τ) (C + D) :=
  ⟨h.cont.sub h'.cont, fun τ => (norm_sub_le _ _).trans (by rw [add_div]; exact add_le_add (h.bd τ) (h'.bd τ))⟩

/-- The product with a bounded function. -/
theorem Dec.mul (h : Dec f C) (hg : Continuous g) {M : ℝ} (hM : ∀ τ, ‖g τ‖ ≤ M) : Dec (fun τ => f τ * g τ) (C * M) :=
  ⟨h.cont.mul hg, fun τ => by
    rw [norm_mul, mul_div_right_comm]
    exact mul_le_mul (h.bd τ) (hM τ) (norm_nonneg _) ((norm_nonneg _).trans (h.bd τ))⟩

theorem Dec.smul (h : Dec f C) (a : ℂ) : Dec (fun τ => a * f τ) (‖a‖ * C) :=
  ⟨continuous_const.mul h.cont, fun τ => by
    rw [norm_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (h.bd τ) (norm_nonneg _)⟩

theorem Dec.mono (h : Dec f C) (hCD : C ≤ D) : Dec f D :=
  ⟨h.cont, fun τ => (h.bd τ).trans (by gcongr)⟩

theorem Dec.le4 (h : Dec f C) (τ : ℝ) : ‖f τ‖ ≤ 4 * C := (h.bd τ).trans (by
  rw [div_eq_mul_one_div]; nlinarith [mul_le_mul_of_nonneg_left (inv_hp_sq τ) h.nonneg])

theorem Lc_add (h : Dec f C) (h' : Dec g D) : Lc (fun τ => f τ + g τ) = Lc f + Lc g := by
  simp only [Lc, add_mul]
  rw [integral_add h.integrable h'.integrable]; ring

theorem Lc_sub (h : Dec f C) (h' : Dec g D) : Lc (fun τ => f τ - g τ) = Lc f - Lc g := by
  simp only [Lc, sub_mul]
  rw [integral_sub h.integrable h'.integrable]; ring

theorem Lc_smul (a : ℂ) (f : ℝ → ℂ) : Lc (fun τ => a * f τ) = a * Lc f := by
  simp only [Lc, mul_assoc]
  rw [integral_const_mul]; ring

theorem wgt_neg (τ : ℝ) : wgt (-τ) = -wgt τ := by simp [wgt, neg_div]

/-- The odd part gives twice the integral. -/
theorem integral_odd (h : Dec f C) :
    Integrable (fun τ => (f τ - f (-τ)) * wgt τ) ∧ ∫ τ, (f τ - f (-τ)) * wgt τ = 2 * (Real.pi * Complex.I) * Lc f := by
  have i1 := h.integrable
  have i2 : Integrable fun τ : ℝ => f (-τ) * wgt τ := by
    refine i1.comp_neg.neg.congr (Eventually.of_forall fun τ => ?_)
    simp [wgt_neg]
  have e : ∫ τ : ℝ, f (-τ) * wgt τ = -∫ τ : ℝ, f τ * wgt τ := by
    rw [← integral_neg_eq_self (fun τ : ℝ => f τ * wgt τ), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp [wgt_neg]
  have hpi : (Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  simp only [sub_mul]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, e, Lc]
  field_simp; ring

/-! ### Exponentials -/

theorem exp_sub_one {z : ℂ} (hz : 0 ≤ z.re) : ‖Complex.exp (-z) - 1‖ ≤ ‖z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := fun w => Complex.exp (-w)) (f' := fun w => -Complex.exp (-w))
    (s := {w : ℂ | 0 ≤ w.re}) (C := 1) (x := 0) (y := z)
    (fun w _ => by
      have := ((hasDerivAt_neg w).cexp)
      simpa using this.hasDerivWithinAt)
    (fun w hw => by
      rw [norm_neg, Complex.norm_exp, Real.exp_le_one_iff]; simpa using hw)
    (convex_halfSpace_re_ge 0) (by simp) hz
  simpa using h

theorem exp_sub_exp {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) : ‖Complex.exp (-z) - Complex.exp (-w)‖ ≤ ‖z - w‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := fun w => Complex.exp (-w)) (f' := fun w => -Complex.exp (-w))
    (s := {w : ℂ | 0 ≤ w.re}) (C := 1) (x := w) (y := z)
    (fun w _ => by
      have := ((hasDerivAt_neg w).cexp)
      simpa using this.hasDerivWithinAt)
    (fun w hw => by
      rw [norm_neg, Complex.norm_exp, Real.exp_le_one_iff]; simpa using hw)
    (convex_halfSpace_re_ge 0) hw hz
  simpa using h

/-- The remainder of the first order. -/
theorem exp_second {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    ‖Complex.exp (-z) - Complex.exp (-w) + (z - w) * Complex.exp (-w)‖ ≤ ‖z - w‖ ^ 2 := by
  set S : Set ℂ := {v : ℂ | 0 ≤ v.re} ∩ Metric.closedBall w ‖z - w‖
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 0).inter (convex_closedBall _ _)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
    (f := fun v => Complex.exp (-v) + v * Complex.exp (-w)) (f' := fun v => -Complex.exp (-v) + Complex.exp (-w))
    (s := S) (C := ‖z - w‖) (x := w) (y := z)
    (fun v _ => by
      have h1 := ((hasDerivAt_neg v).cexp).add ((hasDerivAt_id v).mul_const (Complex.exp (-w)))
      exact (HasDerivAt.congr_deriv (f := fun v => Complex.exp (-v) + v * Complex.exp (-w)) h1 (by simp)).hasDerivWithinAt)
    (fun v hv => by
      rw [neg_add_eq_sub]
      refine (exp_sub_exp hw hv.1).trans ?_
      have := hv.2
      rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at this)
    hS ⟨hw, by simp⟩ ⟨hz, by simp [dist_eq_norm]⟩
  rw [sq]
  refine le_trans (le_of_eq ?_) h
  congr 1; ring

theorem norm_exp_le {z : ℂ} (hz : 0 ≤ z.re) : ‖Complex.exp (-z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]; simpa using hz

/-- A kernel: continuous, with nonnegative real part and the decay `C / (τ ^ 2 + 1 / 4)`. -/
structure Ker (k : ℝ → ℂ) (C : ℝ) : Prop where
  dec : Dec k C
  re : ∀ τ, 0 ≤ (k τ).re

theorem Ker.exp_cont {k : ℝ → ℂ} (h : Ker k C) (y : ℝ) : Continuous fun τ => Complex.exp (-(y * k τ)) :=
  Complex.continuous_exp.comp (continuous_const.mul h.dec.cont).neg

theorem Ker.re_mul {k : ℝ → ℂ} (h : Ker k C) {y : ℝ} (hy : 0 ≤ y) (τ : ℝ) : 0 ≤ ((y:ℂ) * k τ).re := by
  rw [Complex.re_ofReal_mul]; exact mul_nonneg hy (h.re τ)

theorem Ker.exp_dec {k : ℝ → ℂ} (h : Ker k C) {y : ℝ} (hy : 0 ≤ y) : Dec (fun τ => Complex.exp (-(y * k τ)) - 1) (y * C) :=
  ⟨(h.exp_cont y).sub continuous_const, fun τ => (exp_sub_one (h.re_mul hy τ)).trans (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.dec.bd τ) hy)⟩

theorem Ker.dec_exp {k : ℝ → ℂ} (h : Ker k C) (hf : Dec f D) {y : ℝ} (hy : 0 ≤ y) :
    Dec (fun τ => f τ * Complex.exp (-(y * k τ))) D := by
  have := hf.mul (h.exp_cont y) (M := 1) fun τ => norm_exp_le (h.re_mul hy τ)
  rwa [mul_one] at this

/-- The value of the main integral. -/
theorem gap_line {g T2 y : ℝ} (h : Par g T2 y) (hk : ∃ C, Ker (fun τ => (DD g T2 τ)⁻¹) C) :
    (gap g (Real.sqrt T2) y : ℂ) = Lc fun τ => Complex.exp (-(y * (DD g T2 τ)⁻¹)) - 1 := by
  obtain ⟨C, hk⟩ := hk
  have hT : 0 < T2 := by have := h.hT; nlinarith [sq_nonneg g]
  have hκ : 0 < (T2 - g ^ 2) / 4 := by have := h.hT; linarith
  have hy := h.hs
  have hpar : ∀ N : ℕ, Par g T2 (y / (N + 1)) := fun N => ⟨h.g0, h.g1, h.hT, by positivity⟩
  have hF : ∀ (N : ℕ) (τ : ℝ), FF g T2 (y / (N + 1)) N τ = 1 - ((1 + (y * (DD g T2 τ)⁻¹) / ((N + 1 : ℕ) : ℂ)) ^ (N + 1))⁻¹ := by
    intro N τ
    rw [FF, inv_pow]; push_cast
    congr 4
    rw [div_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have lim1 : Tendsto (fun N : ℕ => ∫ τ : ℝ, FF g T2 (y / (N + 1)) N τ * wgt τ) atTop
      (𝓝 (∫ τ : ℝ, (1 - Complex.exp (-(y * (DD g T2 τ)⁻¹))) * wgt τ)) := by
    refine tendsto_integral_of_dominated_convergence (fun τ => 2 * y * (2 / (1 - g)) * (τ ^ 2 + (T2 - g ^ 2) / 4)⁻¹) ?_
      ((integrable_sq_add hκ).const_mul _) ?_ ?_
    · intro N
      have := prod_integrable (hpar N) N (v := 0) le_rfl (by linarith [h.g0])
      simp only [Complex.ofReal_zero, zero_mul, sub_zero, ww_real] at this
      exact this.aestronglyMeasurable
    · intro N
      refine Eventually.of_forall fun τ => ?_
      have := prod_bound (hpar N) N (z := τ) (by simpa using div_nonneg h.g0 zero_le_two) (by simp)
      rw [ww_real, Complex.ofReal_re] at this
      refine this.trans ?_
      have h1 : ((N:ℝ) + 1) * (y / (N + 1)) = y := by field_simp
      rw [h1]
      have h2 : 0 ≤ y * (2 / (1 - g)) * (τ ^ 2 + (T2 - g ^ 2) / 4)⁻¹ := by
        have := h.g1
        have : 0 < 1 - g := by linarith
        positivity
      linarith
    · refine Eventually.of_forall fun τ => ?_
      refine Tendsto.mul_const _ ?_
      simp_rw [hF]
      refine Tendsto.const_sub _ ?_
      rw [Complex.exp_neg]
      exact Tendsto.inv₀ ((tendsto_add_atTop_iff_nat 1).2 (Complex.tendsto_one_add_div_pow_exp (y * (DD g T2 τ)⁻¹))) (Complex.exp_ne_zero _)
  have lim2 : Tendsto (fun N : ℕ => -(Real.pi * Complex.I) * (disc g T2 (y / (N + 1)) N : ℂ)) atTop
      (𝓝 (-(Real.pi * Complex.I) * (gap g (Real.sqrt T2) y : ℂ))) := by
    refine Tendsto.const_mul _ ((Complex.continuous_ofReal.tendsto _).comp ?_)
    -- `disc` with `N` and the function with `N y / (N + 1)`
    have a1 : Tendsto (fun N : ℕ => gap g (Real.sqrt T2) (N * (y / (N + 1)))) atTop (𝓝 (gap g (Real.sqrt T2) y)) := by
      have hc : ContinuousAt (gap g (Real.sqrt T2)) y := gap_continuousAt_y (Real.sqrt_pos.2 hT) hy
      refine hc.tendsto.comp ?_
      have := (tendsto_natCast_div_add_atTop (1:ℝ)).mul_const y
      rw [one_mul] at this
      exact this.congr fun N => by ring
    have a2 : Tendsto (fun N : ℕ => disc g T2 (y / (N + 1)) N - gap g (Real.sqrt T2) (N * (y / (N + 1)))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ => 4 / (N:ℝ)) ?_ (tendsto_const_div_atTop_nhds_zero_nat 4)
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact disc_gap hT (by positivity) hN
    have := a2.add a1
    rw [zero_add] at this
    exact this.congr fun N => by ring
  have e := tendsto_nhds_unique (lim1.congr fun N => main_integral (hpar N) N) lim2
  have hpi : (Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  have e2 : ∫ τ : ℝ, (Complex.exp (-(y * (DD g T2 τ)⁻¹)) - 1) * wgt τ = -∫ τ : ℝ, (1 - Complex.exp (-(y * (DD g T2 τ)⁻¹))) * wgt τ := by
    rw [← integral_neg]; congr 1; ext τ; ring
  rw [Lc, e2, e]
  field_simp

end LittExact
