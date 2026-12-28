import ZeilbergerUnfairBet.Threshold.Series
import ZeilbergerUnfairBet.Threshold.Gap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# The sign of the score as an integral of the characteristic function
-/

open Finset MeasureTheory Filter Topology

namespace LittThreshold

/-- `τ / (τ ^ 2 + 1 / 4)`. -/
noncomputable def wgt (τ : ℝ) : ℝ := τ / (τ ^ 2 + 1 / 4)

theorem norm_hp_sq (τ : ℝ) : ‖hp τ‖ ^ 2 = τ ^ 2 + 1 / 4 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [hp]; ring

theorem hp_neg_eq (τ : ℝ) : hp (-τ) = 1 - hp τ := by simp only [hp]; push_cast; ring

theorem pt_neg (τ : ℝ) : pt (-τ) = (pt τ)⁻¹ := by
  rw [pt_eq, pt_eq, neg_neg]
  have := hp_ne τ; have := hp_ne (-τ)
  field_simp

theorem pt_conj (τ : ℝ) : (starRingEnd ℂ) (pt τ) = pt (-τ) := by
  simp only [pt, map_div₀, map_sub, map_add, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, map_one]
  rw [show (2 * -Complex.I * (τ:ℂ) - 1) = 2 * Complex.I * ((-τ : ℝ) : ℂ) - 1 by push_cast; ring,
    show (2 * -Complex.I * (τ:ℂ) + 1) = 2 * Complex.I * ((-τ : ℝ) : ℂ) + 1 by push_cast; ring]

theorem hp_mul' (τ : ℝ) : hp τ * hp (-τ) = ((τ ^ 2 + 1 / 4 : ℝ) : ℂ) := by
  simp only [hp]; push_cast
  linear_combination (-(τ:ℂ) ^ 2) * Complex.I_sq

theorem den_pos (τ : ℝ) : 0 < τ ^ 2 + 1 / 4 := by positivity

theorem pt_hasDerivAt (τ : ℝ) : HasDerivAt pt (-Complex.I * pt τ * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
  have h2 : (2 * Complex.I * (τ:ℂ) + 1) ≠ 0 := by
    have : 2 * Complex.I * (τ:ℂ) + 1 = 2 * hp τ := by simp only [hp]; ring
    rw [this]; exact mul_ne_zero two_ne_zero (hp_ne τ)
  have h := ((h1.const_mul (2 * Complex.I)).sub_const 1).div ((h1.const_mul (2 * Complex.I)).add_const 1) h2
  refine h.congr_deriv ?_
  have h3 : ((τ ^ 2 + 1 / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (den_pos τ).ne'
  have h4 : (2 * Complex.I * (τ:ℂ) - 1) * (2 * Complex.I * τ + 1) = -4 * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ) := by
    push_cast; linear_combination (4 * (τ:ℂ) ^ 2) * Complex.I_sq
  rw [pt, div_eq_iff (pow_ne_zero 2 h2)]
  generalize ((τ ^ 2 + 1 / 4 : ℝ) : ℂ) = D at h3 h4
  have h5 : -Complex.I * ((2 * Complex.I * ↑τ - 1) / (2 * Complex.I * ↑τ + 1)) * D⁻¹ * (2 * Complex.I * ↑τ + 1) ^ 2 =
      -Complex.I * ((2 * Complex.I * (τ:ℂ) - 1) * (2 * Complex.I * τ + 1)) * D⁻¹ := by field_simp
  rw [h5, h4]
  field_simp
  ring

theorem zpow_hasDerivAt (k : ℤ) (τ : ℝ) :
    HasDerivAt (fun τ => pt τ ^ k) (-Complex.I * k * pt τ ^ k * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹) τ := by
  have h := (hasDerivAt_zpow k (pt τ) (Or.inl (pt_ne τ))).comp τ (pt_hasDerivAt τ)
  refine h.congr_deriv ?_
  rw [zpow_sub_one₀ (pt_ne τ)]
  have := pt_ne τ
  field_simp

theorem pt_tendsto {F : Filter ℝ} (h : Tendsto (fun τ : ℝ => ‖hp τ‖) F atTop) : Tendsto pt F (𝓝 1) := by
  have h1 : ∀ τ, pt τ = 1 - (hp τ)⁻¹ := fun τ => by
    have := hp_ne τ
    rw [pt_eq, hp_neg_eq]; field_simp; ring
  have h2 : Tendsto (fun τ => (hp τ)⁻¹) F (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv]
    exact h.inv_tendsto_atTop
  have := h2.const_sub 1
  rw [sub_zero] at this
  exact this.congr fun τ => (h1 τ).symm

theorem abs_le_hp' (τ : ℝ) : |τ| ≤ ‖hp τ‖ := by
  have := Complex.abs_im_le_norm (hp τ)
  simpa [hp] using this

theorem norm_pt (τ : ℝ) : ‖pt τ‖ = 1 := by
  have h : ‖hp (-τ)‖ = ‖hp τ‖ := by
    have h1 := norm_hp_sq τ
    have h2 := norm_hp_sq (-τ)
    rw [neg_sq, ← h1] at h2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  rw [pt_eq, norm_div, norm_neg, h, div_self (norm_ne_zero_iff.2 (hp_ne τ))]

theorem integrable_den : Integrable fun τ : ℝ => (τ ^ 2 + 1 / 4)⁻¹ := by
  have h := integrable_inv_one_add_sq.comp_mul_left' (R := 2) two_ne_zero
  refine (h.const_mul 4).congr (Eventually.of_forall fun τ => ?_)
  have := (den_pos τ).ne'
  have h2 : 1 + (2 * τ) ^ 2 ≠ 0 := by positivity
  simp only
  field_simp; ring

theorem zpow_integrable (k : ℤ) : Integrable fun τ : ℝ => pt τ ^ k * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ := by
  refine integrable_den.mono' ?_ (Eventually.of_forall fun τ => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine Continuous.mul (continuous_iff_continuousAt.2 fun τ => (zpow_hasDerivAt k τ).continuousAt) ?_
    exact Continuous.inv₀ (by fun_prop) fun τ => Complex.ofReal_ne_zero.2 (den_pos τ).ne'
  · rw [norm_mul, norm_zpow, norm_pt, one_zpow, one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (den_pos τ).le]

/-- The mean over the circle of `t ^ k` is zero. -/
theorem integral_zpow {k : ℤ} (hk : k ≠ 0) : ∫ τ : ℝ, pt τ ^ k * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ = 0 := by
  have ht : Tendsto (fun τ : ℝ => ‖hp τ‖) atTop atTop :=
    tendsto_atTop_mono (fun τ => (le_abs_self τ).trans (abs_le_hp' τ)) tendsto_id
  have hb : Tendsto (fun τ : ℝ => ‖hp τ‖) atBot atTop :=
    tendsto_atTop_mono (fun τ => abs_le_hp' τ) tendsto_abs_atBot_atTop
  have lim : ∀ {F : Filter ℝ}, Tendsto (fun τ : ℝ => ‖hp τ‖) F atTop → Tendsto (fun τ => pt τ ^ k) F (𝓝 1) := by
    intro F h
    have := ((continuousAt_zpow₀ (1:ℂ) k (Or.inl one_ne_zero)).tendsto).comp (pt_tendsto h)
    rw [one_zpow] at this
    exact this
  have hi := (zpow_integrable k).const_mul (-Complex.I * k)
  have h := integral_of_hasDerivAt_of_tendsto (fun τ => zpow_hasDerivAt k τ)
    (hi.congr (Eventually.of_forall fun τ => by simp only; ring)) (lim hb) (lim ht)
  rw [sub_self] at h
  have e : ∀ τ : ℝ, -Complex.I * k * pt τ ^ k * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ =
      (-Complex.I * k) * (pt τ ^ k * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹) := fun τ => by ring
  simp_rw [e] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Int.cast_ne_zero.2 hk))

/-- The integrand for the sign of `k`. -/
noncomputable def sg (k : ℤ) (τ : ℝ) : ℂ := (pt τ ^ k - pt (-τ) ^ k) * wgt τ

theorem sg_succ (k : ℤ) (τ : ℝ) : sg (k + 1) τ = sg k τ + Complex.I / 2 *
    (pt τ ^ (k + 1) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ + pt τ ^ k * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ +
      (pt τ ^ (-k) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ + pt τ ^ (-k - 1) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹)) := by
  have hz := pt_ne τ
  have key : (τ : ℂ) * (pt τ - 1) = Complex.I / 2 * (pt τ + 1) := by
    have h := hp_ne τ
    have h1 : pt τ * hp τ = -hp (-τ) := by rw [pt_eq]; field_simp
    refine mul_right_cancel₀ h ?_
    have e1 : (τ : ℂ) * (pt τ - 1) * hp τ = τ * (pt τ * hp τ - hp τ) := by ring
    have e2 : Complex.I / 2 * (pt τ + 1) * hp τ = Complex.I / 2 * (pt τ * hp τ + hp τ) := by ring
    rw [e1, e2, h1]; simp only [hp]; push_cast
    linear_combination (-(τ:ℂ)) * Complex.I_sq
  have e3 : ∀ k : ℤ, pt (-τ) ^ k = pt τ ^ (-k) := fun k => by rw [pt_neg, inv_zpow, zpow_neg]
  have e4 : ((wgt τ : ℝ) : ℂ) = τ * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ := by
    rw [wgt, div_eq_mul_inv]; push_cast; ring
  simp only [sg, e3, e4]
  have e5 : pt τ ^ (k + 1) = pt τ ^ k * pt τ := zpow_add_one₀ hz k
  have e6 : pt τ ^ (-k) = pt τ ^ (-k - 1) * pt τ := by rw [← zpow_add_one₀ hz]; congr 1; ring
  rw [show -(k + 1) = -k - 1 by ring, e5, e6]
  generalize ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ = D
  linear_combination (pt τ ^ k * D + pt τ ^ (-k - 1) * D) * key

theorem integral_den : ∫ τ : ℝ, ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ = 2 * Real.pi := by
  have h := Measure.integral_comp_mul_left (fun s : ℝ => (1 + s ^ 2)⁻¹) 2
  rw [integral_univ_inv_one_add_sq] at h
  have e : ∀ τ : ℝ, ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ = ((4 * (1 + (2 * τ) ^ 2)⁻¹ : ℝ) : ℂ) := fun τ => by
    rw [← Complex.ofReal_inv]; congr 1
    have := (den_pos τ).ne'
    have h2 : 1 + (2 * τ) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  simp_rw [e]
  rw [integral_complex_ofReal, integral_const_mul, h, abs_of_pos (by norm_num), smul_eq_mul]
  push_cast; ring

theorem sg_integral_nat (k : ℕ) : Integrable (sg k) ∧
    ∫ τ, sg k τ = 2 * Real.pi * Complex.I * (if k = 0 then 0 else 1) := by
  induction k with
  | zero =>
    have : sg ((0:ℕ) : ℤ) = fun _ => 0 := by ext τ; simp [sg]
    rw [this]; simp
  | succ k ih =>
    have e : sg ((k + 1 : ℕ) : ℤ) = fun τ => sg k τ + Complex.I / 2 *
        (pt τ ^ ((k:ℤ) + 1) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ + pt τ ^ (k:ℤ) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ +
          (pt τ ^ (-(k:ℤ)) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ + pt τ ^ (-(k:ℤ) - 1) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹)) := by
      ext τ; rw [Nat.cast_succ]; exact sg_succ k τ
    have i1 := zpow_integrable ((k:ℤ) + 1)
    have i2 := zpow_integrable (k:ℤ)
    have i3 := zpow_integrable (-(k:ℤ))
    have i4 := zpow_integrable (-(k:ℤ) - 1)
    have i12 : Integrable fun τ : ℝ => pt τ ^ ((k:ℤ) + 1) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ + pt τ ^ (k:ℤ) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ := i1.add i2
    have i34 : Integrable fun τ : ℝ => pt τ ^ (-(k:ℤ)) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ + pt τ ^ (-(k:ℤ) - 1) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ := i3.add i4
    have i5 : Integrable fun τ : ℝ => Complex.I / 2 *
        (pt τ ^ ((k:ℤ) + 1) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ + pt τ ^ (k:ℤ) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ +
          (pt τ ^ (-(k:ℤ)) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ + pt τ ^ (-(k:ℤ) - 1) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹)) := (i12.add i34).const_mul _
    rw [e]
    refine ⟨ih.1.add i5, ?_⟩
    have a1 : ∫ τ : ℝ, (pt τ ^ ((k:ℤ) + 1) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ + pt τ ^ (k:ℤ) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ +
          (pt τ ^ (-(k:ℤ)) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ + pt τ ^ (-(k:ℤ) - 1) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹)) =
        (∫ τ : ℝ, pt τ ^ (k:ℤ) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹) + ∫ τ : ℝ, pt τ ^ (-(k:ℤ)) * ((τ ^ 2 + 1 / 4 : ℝ) : ℂ)⁻¹ := by
      rw [integral_add i12 i34]
      have b1 := integral_add i1 i2
      have b2 := integral_add i3 i4
      rw [integral_zpow (show (k:ℤ) + 1 ≠ 0 by omega), zero_add] at b1
      rw [integral_zpow (show -(k:ℤ) - 1 ≠ 0 by omega), add_zero] at b2
      exact congrArg₂ (· + ·) b1 b2
    rw [integral_add ih.1 i5, integral_const_mul, a1, ih.2]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, integral_den]
      simp; ring
    · rw [integral_zpow (show (k:ℤ) ≠ 0 by omega), integral_zpow (show -(k:ℤ) ≠ 0 by omega)]
      simp [hk.ne']

theorem sg_integral (k : ℤ) : Integrable (sg k) ∧ ∫ τ, sg k τ = 2 * Real.pi * Complex.I * (Int.sign k : ℂ) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · obtain ⟨h1, h2⟩ := sg_integral_nat n
    refine ⟨h1, h2.trans ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [if_neg hn.ne', Int.sign_eq_one_of_pos (by exact_mod_cast hn)]; simp
  · obtain ⟨h1, h2⟩ := sg_integral_nat n
    have e : sg (-(n:ℤ)) = fun τ => -sg n τ := by
      ext τ
      have e3 : ∀ k : ℤ, pt (-τ) ^ k = pt τ ^ (-k) := fun k => by rw [pt_neg, inv_zpow, zpow_neg]
      simp only [sg, e3, neg_neg]; ring
    rw [e, integral_neg, h2]
    refine ⟨h1.neg, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [if_neg hn.ne', Int.sign_neg, Int.sign_eq_one_of_pos (by exact_mod_cast hn)]; simp

variable {q : ℕ} [NeZero q]

theorem av_integral (n : ℕ) (g : (ℕ → Fin q) → ℝ → ℂ) (hg : ∀ x, Integrable (g x)) :
    Integrable (fun τ => av n fun x => g x τ) ∧ ∫ τ, av n (fun x => g x τ) = av n fun x => ∫ τ, g x τ := by
  induction n generalizing g with
  | zero => exact ⟨hg _, rfl⟩
  | succ n ih =>
    have h1 : ∀ x : ℕ → Fin q, Integrable fun τ => (q:ℂ)⁻¹ * ∑ a, g (Function.update x n a) τ := fun x =>
      (integrable_finsetSum _ fun a _ => hg _).const_mul _
    obtain ⟨h2, h3⟩ := ih (fun x τ => (q:ℂ)⁻¹ * ∑ a, g (Function.update x n a) τ) h1
    refine ⟨h2, h3.trans ?_⟩
    simp only [av]
    congr 1; ext x
    rw [integral_const_mul, integral_finsetSum _ fun a _ => hg _]

/-- The probability that `A` wins less the probability that `B` wins, in `n` letters. -/
noncomputable def dlt (l : ℕ) (A B : ℕ → Fin q) (n : ℕ) : ℂ := av n fun x => (Int.sign (score l A B n x) : ℂ)

theorem dlt_eq (l : ℕ) (A B : ℕ → Fin q) (n : ℕ) :
    Integrable (fun τ => (chi l A B (pt τ) n - chi l A B (pt (-τ)) n) * wgt τ) ∧
    2 * Real.pi * Complex.I * dlt l A B n = ∫ τ, (chi l A B (pt τ) n - chi l A B (pt (-τ)) n) * wgt τ := by
  have e : ∀ τ, (chi l A B (pt τ) n - chi l A B (pt (-τ)) n) * wgt τ = av n fun x => sg (score l A B n x) τ := by
    intro τ
    have h : (fun x => sg (score l A B n x) τ) = fun x =>
        (wgt τ : ℂ) * pt τ ^ score l A B n x + (-(wgt τ : ℂ)) * pt (-τ) ^ score l A B n x := by
      ext x; simp only [sg]; ring
    rw [h, av_add, av_mul, av_mul, chi, chi]; ring
  obtain ⟨h1, h2⟩ := av_integral n (fun x => sg (score l A B n x)) fun x => (sg_integral _).1
  simp_rw [e]
  refine ⟨h1, ?_⟩
  rw [h2, dlt, ← av_mul]
  congr 1; ext x
  exact ((sg_integral _).2).symm

end LittThreshold
