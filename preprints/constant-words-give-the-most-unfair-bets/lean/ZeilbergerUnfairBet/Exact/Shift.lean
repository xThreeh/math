import ZeilbergerUnfairBet.Exact.Model

/-!
# The sign of two integrals, on a lower line
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

/-- `(2 / (1 + i ...))`: the value of `H` as a function of a complex variable. -/
noncomputable def Hz (h : ℝ) (z : ℂ) : ℂ := DD h ((1 + h) ^ 2) z

/-- The even positive factor. -/
noncomputable def Ez (h y : ℝ) (z : ℂ) : ℂ := (Hz h z)⁻¹ * (Hz h z)⁻¹ * Complex.exp (-(y * (Hz h z)⁻¹))

theorem Hz_real (h τ : ℝ) : Hz h τ = hp τ * (hp (-τ) + h) := by
  rw [Hz, DD, hp, hp]; push_cast
  linear_combination ((h:ℂ) ^ 2 / 4 + (τ:ℂ) ^ 2) * Complex.I_sq

theorem k0_Hz (h τ : ℝ) : k0 h τ = (Hz h τ)⁻¹ := by rw [Hz_real, k0, mm, mul_inv]

variable {h y : ℝ}

theorem Hz_re (hh : 0 ≤ h) (h1 : h < 1) {z : ℂ} (a : -(h / 2) ≤ z.im) (b : z.im ≤ 0) : z.re ^ 2 + 1 / 4 ≤ (Hz h z).re := by
  have := DD_pos (g := h) (T2 := (1 + h) ^ 2) (s := 1) ⟨hh, h1, by nlinarith, one_pos⟩ a b
  rw [Hz]; nlinarith

theorem Ez_norm (hh : 0 ≤ h) (h1 : h < 1) (hy : 0 ≤ y) {z : ℂ} (a : -(h / 2) ≤ z.im) (b : z.im ≤ 0) :
    ‖Ez h y z‖ ≤ (z.re ^ 2 + 1 / 4)⁻¹ * (z.re ^ 2 + 1 / 4)⁻¹ := by
  have h2 := Hz_re hh h1 a b
  have h3 : 0 < z.re ^ 2 + 1 / 4 := by positivity
  have h4 : ‖(Hz h z)⁻¹‖ ≤ (z.re ^ 2 + 1 / 4)⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ h3 (h2.trans (Complex.re_le_norm _))
  have h5 : 0 ≤ ((y:ℂ) * (Hz h z)⁻¹).re := by
    rw [Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_nonneg hy (div_nonneg (h3.le.trans h2) (Complex.normSq_nonneg _))
  rw [Ez, norm_mul, norm_mul]
  calc _ ≤ (z.re ^ 2 + 1 / 4)⁻¹ * (z.re ^ 2 + 1 / 4)⁻¹ * 1 := by gcongr; exact norm_exp_le h5
    _ = _ := mul_one _

/-- The value on the lower line. -/
theorem Hz_line (h x : ℝ) : Hz h (x - (h / 2 : ℝ) * Complex.I) = ((x ^ 2 + (1 + h) ^ 2 / 4 : ℝ) : ℂ) := by
  rw [Hz, DD]; push_cast; ring

theorem Ez_line (h y x : ℝ) : Ez h y (x - (h / 2 : ℝ) * Complex.I) =
    (((x ^ 2 + (1 + h) ^ 2 / 4)⁻¹ * (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹ * Real.exp (-(y * (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹)) : ℝ) : ℂ) := by
  rw [Ez, Hz_line]; push_cast; ring_nf

theorem ww_line (hh : 0 ≤ h) (h1 : h < 1) (x : ℝ) : ww (x - (h / 2 : ℝ) * Complex.I) =
    (x - h / 2 * Complex.I) * (((1 + h) / 2 - x * Complex.I) * ((1 - h) / 2 + x * Complex.I)) *
      (((((1 + h) / 2) ^ 2 + x ^ 2) * (((1 - h) / 2) ^ 2 + x ^ 2))⁻¹ : ℝ) := by
  have a1 : (0:ℝ) < ((1 + h) / 2) ^ 2 + x ^ 2 := by positivity
  have a2 : (0:ℝ) < ((1 - h) / 2) ^ 2 + x ^ 2 := by
    have : 0 < 1 - h := by linarith
    positivity
  have e1 : ((x:ℂ) - (h / 2 : ℝ) * Complex.I - Complex.I / 2) * (x + ((1 + h) / 2 : ℝ) * Complex.I) = ((((1 + h) / 2) ^ 2 + x ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination (-((1 + (h:ℂ)) / 2) ^ 2) * Complex.I_sq
  have e2 : ((x:ℂ) - (h / 2 : ℝ) * Complex.I + Complex.I / 2) * (x - ((1 - h) / 2 : ℝ) * Complex.I) = ((((1 - h) / 2) ^ 2 + x ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination (-((1 - (h:ℂ)) / 2) ^ 2) * Complex.I_sq
  have b1 : ((((1 + h) / 2) ^ 2 + x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 a1.ne'
  have b2 : ((((1 - h) / 2) ^ 2 + x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 a2.ne'
  have c1 : ((x:ℂ) - (h / 2 : ℝ) * Complex.I - Complex.I / 2)⁻¹ = (x + ((1 + h) / 2 : ℝ) * Complex.I) * ((((1 + h) / 2) ^ 2 + x ^ 2 : ℝ) : ℂ)⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_assoc, e1, mul_inv_cancel₀ b1]
  have c2 : ((x:ℂ) - (h / 2 : ℝ) * Complex.I + Complex.I / 2)⁻¹ = (x - ((1 - h) / 2 : ℝ) * Complex.I) * ((((1 - h) / 2) ^ 2 + x ^ 2 : ℝ) : ℂ)⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_assoc, e2, mul_inv_cancel₀ b2]
  rw [ww, c1, c2, Complex.ofReal_inv, Complex.ofReal_mul, mul_inv]
  field_simp
  push_cast
  ring_nf
  have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, i2]; ring
  simp only [i2, i3]
  ring

/-- The integrand on the plane. -/
noncomputable def Fz (R : ℂ → ℂ) (h y : ℝ) (z : ℂ) : ℂ := R z * Ez h y z * ww z

theorem Fz_real (R : ℂ → ℂ) (h y τ : ℝ) : Fz R h y τ = R τ * (k0 h τ * k0 h τ) * Complex.exp (-(y * k0 h τ)) * wgt τ := by
  rw [Fz, Ez, ← k0_Hz, ww_real]; ring

/-- The change of line. -/
theorem Lc_shift (hh : 0 ≤ h) (h1 : h < 1) (hy : 0 ≤ y) {R : ℂ → ℂ} (hR : Differentiable ℂ R) {M : ℝ}
    (hM : ∀ z : ℂ, -(h / 2) ≤ z.im → z.im ≤ 0 → ‖R z‖ ≤ M * (z.re ^ 2 + 1 / 4)) :
    (Integrable fun x : ℝ => Fz R h y (x - (h / 2 : ℝ) * Complex.I)) ∧
      (Lc fun τ => R τ * (k0 h τ * k0 h τ) * Complex.exp (-(y * k0 h τ))) =
        (Real.pi * Complex.I)⁻¹ * ∫ x : ℝ, Fz R h y (x - (h / 2 : ℝ) * Complex.I) := by
  set v : ℝ := h / 2 with hv
  have hv0 : 0 ≤ v := by positivity
  have hg1 : 0 < 1 - h := by linarith
  have hFb : ∀ z : ℂ, -v ≤ z.im → z.im ≤ 0 → ‖Fz R h y z‖ ≤ M * (2 / (1 - h)) * (z.re ^ 2 + 1 / 4)⁻¹ := by
    intro z a b
    have h3 : 0 < z.re ^ 2 + 1 / 4 := by positivity
    have hM0 := (norm_nonneg _).trans (hM z a b)
    rw [Fz, norm_mul, norm_mul]
    calc _ ≤ (M * (z.re ^ 2 + 1 / 4)) * ((z.re ^ 2 + 1 / 4)⁻¹ * (z.re ^ 2 + 1 / 4)⁻¹) * (2 / (1 - h)) :=
          mul_le_mul (mul_le_mul (hM z a b) (Ez_norm hh h1 hy a b) (norm_nonneg _) hM0) (ww_norm hh h1 a b) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hFd : DifferentiableOn ℂ (Fz R h y) {z | -v ≤ z.im ∧ z.im ≤ 0} := by
    rintro z ⟨a, b⟩
    have h2 := Hz_re hh h1 a b
    have hD : Hz h z ≠ 0 := fun h0 => by rw [h0] at h2; simp at h2; nlinarith [sq_nonneg z.re]
    obtain ⟨n1, n2⟩ := ww_ne a b
    have a' : z - Complex.I / 2 ≠ 0 := norm_pos_iff.1 (by linarith)
    have b' : z + Complex.I / 2 ≠ 0 := norm_pos_iff.1 (by linarith)
    have d1 : DifferentiableAt ℂ (Hz h) z := by unfold Hz DD; fun_prop
    have d2 : DifferentiableAt ℂ (fun z => (Hz h z)⁻¹) z := d1.inv hD
    have d3 : DifferentiableAt ℂ (Ez h y) z := (d2.mul d2).mul ((d2.const_mul (y:ℂ)).neg.cexp)
    have e1 : DifferentiableAt ℂ (fun z : ℂ => (z - Complex.I / 2)⁻¹) z := (differentiableAt_id.sub_const _).inv a'
    have e2 : DifferentiableAt ℂ (fun z : ℂ => (z + Complex.I / 2)⁻¹) z := (differentiableAt_id.add_const _).inv b'
    have d4 : DifferentiableAt ℂ ww z := (e1.add e2).const_mul (1 / 2)
    exact ((hR z).mul d3 |>.mul d4).differentiableWithinAt
  have him : ∀ x : ℝ, ((x:ℂ) - v * Complex.I).im = -v := fun x => by simp
  have hre : ∀ x : ℝ, ((x:ℂ) - v * Complex.I).re = x := fun x => by simp
  have hint : ∀ w : ℝ, 0 ≤ w → w ≤ v → Integrable fun x : ℝ => Fz R h y (x - w * Complex.I) := by
    intro w hw0 hw
    have him : ∀ x : ℝ, ((x:ℂ) - w * Complex.I).im = -w := fun x => by simp
    have hre : ∀ x : ℝ, ((x:ℂ) - w * Complex.I).re = x := fun x => by simp
    refine (integrable_den.const_mul (M * (2 / (1 - h)))).mono' ?_ (Eventually.of_forall fun x => ?_)
    · have := hFd.continuousOn.comp_continuous (f := fun x : ℝ => (x:ℂ) - w * Complex.I) (by fun_prop)
        fun x => by simp only [mem_ofPred_eq, him]; constructor <;> linarith
      exact this.aestronglyMeasurable
    · have := hFb (x - w * Complex.I) (by rw [him]; linarith) (by rw [him]; linarith)
      rwa [hre] at this
  have i0 : Integrable fun x : ℝ => Fz R h y x := by simpa using hint 0 le_rfl hv0
  have i1 := hint v hv0 le_rfl
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hM 0 (by simpa using hv0) (by simp))
    simp at this; linarith
  have hMp : 0 ≤ M * (2 / (1 - h)) := by positivity
  have hC : ∀ z : ℂ, -v ≤ z.im → z.im ≤ 0 → 1 ≤ |z.re| → ‖Fz R h y z‖ ≤ M * (2 / (1 - h)) / z.re ^ 2 := fun z a b hz => by
    have h3 : 0 < z.re ^ 2 := by have : 0 < |z.re| := by linarith
                                 rw [← sq_abs]; positivity
    rw [div_eq_mul_inv (M * (2 / (1 - h)))]
    exact (hFb z a b).trans (mul_le_mul_of_nonneg_left (inv_anti₀ h3 (by linarith)) hMp)
  refine ⟨i1, ?_⟩
  rw [← integral_line hv0 hFd hC i0 i1, Lc]
  simp_rw [Fz_real]

/-- An integral with a factor whose imaginary part is negative on the lower line. -/
theorem Lc_neg (hh : 0 ≤ h) (h1 : h < 1) (hy : 0 ≤ y) {R : ℂ → ℂ} (hR : Differentiable ℂ R) {M c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ z : ℂ, -(h / 2) ≤ z.im → z.im ≤ 0 → ‖R z‖ ≤ M * (z.re ^ 2 + 1 / 4))
    (hneg : ∀ x : ℝ, (R (x - (h / 2 : ℝ) * Complex.I) * ww (x - (h / 2 : ℝ) * Complex.I)).im ≤ if x ∈ Icc (1:ℝ) 2 then -c else 0) :
    (Lc fun τ => R τ * (k0 h τ * k0 h τ) * Complex.exp (-(y * k0 h τ))).re ≤ -(c * Real.exp (-y) / 100) := by
  obtain ⟨i1, e0⟩ := Lc_shift hh h1 hy hR hM
  set v : ℝ := h / 2 with hv
  have hpi := Real.pi_pos
  have e1 : ∀ w : ℂ, ((Real.pi * Complex.I)⁻¹ * w).re = Real.pi⁻¹ * w.im := fun w => by
    rw [mul_inv, Complex.inv_I, ← Complex.ofReal_inv, mul_assoc, Complex.re_ofReal_mul]; simp
  rw [e0, e1]
  have e2 : (∫ x : ℝ, Fz R h y (x - v * Complex.I)).im = ∫ x : ℝ, (Fz R h y (x - v * Complex.I)).im := by
    have := (Complex.imCLM.integral_comp_comm i1)
    simpa using this.symm
  rw [e2]
  have ii : Integrable fun x : ℝ => (Fz R h y (x - v * Complex.I)).im := i1.im
  have hE2 : 0 < Real.exp (-y) := Real.exp_pos _
  have hub : ∫ x : ℝ, (Fz R h y (x - v * Complex.I)).im ≤ ∫ x : ℝ, (Icc (1:ℝ) 2).indicator (fun _ => -(c * Real.exp (-y) / 25)) x := by
    refine integral_mono ii ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))) fun x => ?_
    have h4 := hneg x
    have e3 : Fz R h y (x - v * Complex.I) = (((x ^ 2 + (1 + h) ^ 2 / 4)⁻¹ * (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹ * Real.exp (-(y * (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹)) : ℝ) : ℂ) *
        (R (x - v * Complex.I) * ww (x - v * Complex.I)) := by
      rw [Fz, Ez_line]; ring
    simp only
    rw [e3, Complex.im_ofReal_mul]
    have hw : 0 < (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹ * (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹ * Real.exp (-(y * (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹)) := by positivity
    by_cases hx : x ∈ Icc (1:ℝ) 2
    · rw [if_pos hx] at h4
      rw [indicator_of_mem hx]
      have hx1 := hx.1
      have hx2 := hx.2
      have q1 : x ^ 2 + (1 + h) ^ 2 / 4 ≤ 5 := by nlinarith
      have q2 : 1 ≤ x ^ 2 + (1 + h) ^ 2 / 4 := by nlinarith [sq_nonneg (1 + h)]
      have q3 : (5:ℝ)⁻¹ ≤ (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹ := inv_anti₀ (by linarith) q1
      have q4 : (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ q2
      have q5 : Real.exp (-y) ≤ Real.exp (-(y * (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹)) := Real.exp_le_exp.2 (by nlinarith)
      have q6 : 5⁻¹ * 5⁻¹ * Real.exp (-y) ≤ (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹ * (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹ * Real.exp (-(y * (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹)) := by gcongr
      calc _ ≤ ((x ^ 2 + (1 + h) ^ 2 / 4)⁻¹ * (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹ * Real.exp (-(y * (x ^ 2 + (1 + h) ^ 2 / 4)⁻¹))) * (-c) :=
            mul_le_mul_of_nonneg_left h4 hw.le
        _ ≤ _ := by nlinarith
    · rw [if_neg hx] at h4
      rw [indicator_of_notMem hx]
      exact mul_nonpos_of_nonneg_of_nonpos hw.le h4
  rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at hub
  have h7 : Real.pi⁻¹ * ∫ x : ℝ, (Fz R h y (x - v * Complex.I)).im ≤ Real.pi⁻¹ * -(c * Real.exp (-y) / 25) := by
    refine mul_le_mul_of_nonneg_left (hub.trans (le_of_eq ?_)) (by positivity)
    rw [smul_eq_mul]; norm_num
  refine h7.trans ?_
  have h8 : (4:ℝ)⁻¹ ≤ Real.pi⁻¹ := inv_anti₀ hpi Real.pi_le_four
  have h9 : 0 ≤ c * Real.exp (-y) := by positivity
  nlinarith

/-- The effect of a border of the word that is not constant. -/
theorem sign_tail (hh : 0 ≤ h) (h1 : h < 1) (hy : 0 ≤ y) {σ : ℝ} (hσ : 0 ≤ σ) (hσh : σ ≤ h) :
    (Lc fun τ => (hp (-τ) + σ) * (k0 h τ * k0 h τ) * Complex.exp (-(y * k0 h τ))).re ≤ -(Real.exp (-y) / 2200) := by
  have key := Lc_neg hh h1 hy (R := fun z => 1 / 2 - Complex.I * z + σ) (by fun_prop) (M := 10) (c := 1 / 22) (by norm_num)
    (fun z a b => by
      have n1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      have n2 : |z.im| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      have n3 : ‖1 / 2 - Complex.I * z + (σ:ℂ)‖ ≤ 1 / 2 + ‖z‖ + σ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (by norm_num) (by simp))) ?_)
        rw [Complex.norm_real, Real.norm_of_nonneg hσ]
      have n4 : |z.re| ≤ z.re ^ 2 + 1 / 4 := by rw [← sq_abs]; nlinarith [sq_nonneg (|z.re| - 1 / 2)]
      nlinarith [sq_nonneg z.re])
    (fun x => by
      have hD : 0 < (((1 + h) / 2) ^ 2 + x ^ 2) * (((1 - h) / 2) ^ 2 + x ^ 2) := by
        have : 0 < 1 - h := by linarith
        positivity
      rw [ww_line hh h1, ← mul_assoc, Complex.im_mul_ofReal]
      have e : ((1 / 2 - Complex.I * ((x:ℂ) - (h / 2 : ℝ) * Complex.I) + σ) *
          ((x - h / 2 * Complex.I) * (((1 + h) / 2 - x * Complex.I) * ((1 - h) / 2 + x * Complex.I)))).im =
          -((x ^ 2 + h * ((1 + h) / 2) / 2) * (((1 - h) / 2) ^ 2 + x ^ 2)) + σ * (h / 2) * (x ^ 2 - (1 + h) / 2 * ((1 - h) / 2)) := by
        have : (1 / 2 - Complex.I * ((x:ℂ) - (h / 2 : ℝ) * Complex.I) + σ) *
          ((x - h / 2 * Complex.I) * (((1 + h) / 2 - x * Complex.I) * ((1 - h) / 2 + x * Complex.I))) =
          ((((1 - h) / 2 + σ : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) * (((x : ℝ) : ℂ) + ((-(h / 2) : ℝ) : ℂ) * Complex.I) *
            ((((1 + h) / 2 : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) * ((((1 - h) / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I) := by
          push_cast
          linear_combination ((h:ℂ) / 2 * ((x - h / 2 * Complex.I) * (((1 + h) / 2 - x * Complex.I) * ((1 - h) / 2 + x * Complex.I)))) * Complex.I_sq
        rw [this]
        simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
        ring
      rw [e]
      have hnum : -((x ^ 2 + h * ((1 + h) / 2) / 2) * (((1 - h) / 2) ^ 2 + x ^ 2)) + σ * (h / 2) * (x ^ 2 - (1 + h) / 2 * ((1 - h) / 2)) ≤ -(x ^ 2 * x ^ 2) := by
        have t1 : σ * (h / 2) * x ^ 2 ≤ h * (h / 2) * x ^ 2 := by gcongr
        have t2 : 0 ≤ σ * (h / 2) * ((1 + h) / 2 * ((1 - h) / 2)) := by
          have : 0 < 1 - h := by linarith
          positivity
        have t3 : 0 ≤ x ^ 2 * (1 - h) := mul_nonneg (sq_nonneg x) (by linarith)
        have t4 : 0 ≤ h * (1 + h) * (1 - h) ^ 2 := by positivity
        nlinarith
      split_ifs with hx
      · have hx1 := hx.1
        have hx2 := hx.2
        have r1 : (((1 + h) / 2) ^ 2 + x ^ 2) * (((1 - h) / 2) ^ 2 + x ^ 2) ≤ 5 * (17 / 4) := by gcongr <;> nlinarith
        have r2 : 1 ≤ x ^ 2 * x ^ 2 := by nlinarith [mul_self_nonneg (x ^ 2 - 1)]
        rw [← div_eq_mul_inv, div_le_iff₀ hD]
        nlinarith
      · refine mul_nonpos_of_nonpos_of_nonneg (hnum.trans ?_) (inv_pos.2 hD).le
        nlinarith [mul_self_nonneg (x ^ 2)])
  have e : (fun τ : ℝ => (hp (-τ) + σ) * (k0 h τ * k0 h τ) * Complex.exp (-(y * k0 h τ))) =
      fun τ : ℝ => (1 / 2 - Complex.I * (τ:ℂ) + σ) * (k0 h τ * k0 h τ) * Complex.exp (-(y * k0 h τ)) := by
    ext τ; rw [show hp (-τ) = 1 / 2 - Complex.I * τ by rw [hp]; push_cast; ring]
  rw [e]
  refine key.trans (le_of_eq (by ring))

/-- The effect of a short border against the one of a short overlap. -/
theorem sign_border (hh : 0 ≤ h) (h1 : h < 1) (hy : 0 ≤ y) :
    (Lc fun τ => (hp (-τ) + h) * (hp (-τ) + h - hp τ) * (k0 h τ * k0 h τ) * Complex.exp (-(y * k0 h τ))).re ≤ -(Real.exp (-y) / 2200) := by
  have key := Lc_neg hh h1 hy (R := fun z => (1 / 2 - Complex.I * z + h) * (h - 2 * Complex.I * z)) (by fun_prop) (M := 30) (c := 1 / 22) (by norm_num)
    (fun z a b => by
      have n1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      have n2 : |z.im| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      have n3 : ‖1 / 2 - Complex.I * z + (h:ℂ)‖ ≤ 1 / 2 + ‖z‖ + h := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (by norm_num) (by simp))) ?_)
        rw [Complex.norm_real, Real.norm_of_nonneg hh]
      have n5 : ‖(h:ℂ) - 2 * Complex.I * z‖ ≤ h + 2 * ‖z‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ (by simp))
        rw [Complex.norm_real, Real.norm_of_nonneg hh]
      have n4 : |z.re| ≤ z.re ^ 2 + 1 / 4 := by rw [← sq_abs]; nlinarith [sq_nonneg (|z.re| - 1 / 2)]
      have n6 : ‖z‖ ≤ |z.re| + 1 / 2 := by linarith
      rw [norm_mul]
      calc _ ≤ (|z.re| + 2) * (2 * |z.re| + 2) := by
            refine mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity)
        _ = 2 * z.re ^ 2 + 6 * |z.re| + 4 := by rw [← sq_abs z.re]; ring
        _ ≤ _ := by nlinarith [sq_nonneg z.re])
    (fun x => by
      have hD : 0 < (((1 + h) / 2) ^ 2 + x ^ 2) * (((1 - h) / 2) ^ 2 + x ^ 2) := by
        have : 0 < 1 - h := by linarith
        positivity
      rw [ww_line hh h1, ← mul_assoc, Complex.im_mul_ofReal]
      have e : (((1 / 2 - Complex.I * ((x:ℂ) - (h / 2 : ℝ) * Complex.I) + h) * (h - 2 * Complex.I * ((x:ℂ) - (h / 2 : ℝ) * Complex.I))) *
          ((x - h / 2 * Complex.I) * (((1 + h) / 2 - x * Complex.I) * ((1 - h) / 2 + x * Complex.I)))).im =
          -(x ^ 2 * ((1 + h) / 2 * ((1 - h + 2 * h ^ 2) / 2) + (1 + 2 * h) * x ^ 2)) := by
        have : ((1 / 2 - Complex.I * ((x:ℂ) - (h / 2 : ℝ) * Complex.I) + h) * (h - 2 * Complex.I * ((x:ℂ) - (h / 2 : ℝ) * Complex.I))) *
          ((x - h / 2 * Complex.I) * (((1 + h) / 2 - x * Complex.I) * ((1 - h) / 2 + x * Complex.I))) =
          ((((1 + h) / 2 : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) * (((0 : ℝ) : ℂ) + ((-(2 * x) : ℝ) : ℂ) * Complex.I) * (((x : ℝ) : ℂ) + ((-(h / 2) : ℝ) : ℂ) * Complex.I) *
            ((((1 + h) / 2 : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) * ((((1 - h) / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I) := by
          have a1 : 1 / 2 - Complex.I * ((x:ℂ) - (h / 2 : ℝ) * Complex.I) + h = (((1 + h) / 2 : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * Complex.I := by
            push_cast; linear_combination ((h:ℂ) / 2) * Complex.I_sq
          have a2 : (h:ℂ) - 2 * Complex.I * ((x:ℂ) - (h / 2 : ℝ) * Complex.I) = ((0 : ℝ) : ℂ) + ((-(2 * x) : ℝ) : ℂ) * Complex.I := by
            push_cast; linear_combination (h:ℂ) * Complex.I_sq
          rw [a1, a2]; push_cast; ring
        rw [this]
        simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
        ring
      rw [e]
      have hnum : -(x ^ 2 * ((1 + h) / 2 * ((1 - h + 2 * h ^ 2) / 2) + (1 + 2 * h) * x ^ 2)) ≤ -(x ^ 2 * x ^ 2) := by
        have t1 : 0 ≤ (1 + h) / 2 * ((1 - h + 2 * h ^ 2) / 2) := by
          have : 0 < 1 - h := by linarith
          positivity
        have t2 := mul_nonneg (sq_nonneg x) t1
        have t3 : 0 ≤ h * (x ^ 2 * x ^ 2) := by positivity
        nlinarith
      split_ifs with hx
      · have hx1 := hx.1
        have hx2 := hx.2
        have r1 : (((1 + h) / 2) ^ 2 + x ^ 2) * (((1 - h) / 2) ^ 2 + x ^ 2) ≤ 5 * (17 / 4) := by gcongr <;> nlinarith
        have r2 : 1 ≤ x ^ 2 * x ^ 2 := by nlinarith [mul_self_nonneg (x ^ 2 - 1)]
        rw [← div_eq_mul_inv, div_le_iff₀ hD]
        nlinarith
      · refine mul_nonpos_of_nonpos_of_nonneg (hnum.trans ?_) (inv_pos.2 hD).le
        nlinarith [mul_self_nonneg (x ^ 2)])
  have e : (fun τ : ℝ => (hp (-τ) + h) * (hp (-τ) + h - hp τ) * (k0 h τ * k0 h τ) * Complex.exp (-(y * k0 h τ))) =
      fun τ : ℝ => ((1 / 2 - Complex.I * (τ:ℂ) + h) * (h - 2 * Complex.I * τ)) * (k0 h τ * k0 h τ) * Complex.exp (-(y * k0 h τ)) := by
    ext τ
    rw [show hp (-τ) = 1 / 2 - Complex.I * τ by rw [hp]; push_cast; ring, hp]; ring
  rw [e]
  refine key.trans (le_of_eq (by ring))

end LittExact
