import ZeilbergerUnfairBet.Threshold.Unimodal

/-!
# The shape of `y ↦ ∫ exp (-y p) k` when `k` changes sign once, along the level `p = p₀`
-/

open MeasureTheory Set Filter Topology

namespace LittThreshold

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {p k : Ω → ℝ} {P K p₀ : ℝ}

theorem kernel_integrable {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by simpa using hC x)

theorem kernel_continuousOn (hp : Measurable p) (hk : Measurable k) (hp0 : ∀ x, 0 < p x) (hK : ∀ x, |k x| ≤ K) :
    ContinuousOn (fun y => ∫ x, Real.exp (-(y * p x)) * k x ∂μ) (Ici 0) := by
  intro y hy
  refine continuousWithinAt_of_dominated (bound := fun _ => K) ?_ ?_ (integrable_const K) ?_
  · exact Eventually.of_forall fun y => (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    have h1 : Real.exp (-(y * p x)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hy (hp0 x).le; linarith)
    calc _ ≤ 1 * |k x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ K := by simpa using hK x
  · exact Eventually.of_forall fun x => by fun_prop

theorem kernel_hasDerivAt (hp : Measurable p) (hk : Measurable k) (hp0 : ∀ x, 0 < p x) (hP : ∀ x, p x ≤ P)
    (hK : ∀ x, |k x| ≤ K) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => ∫ x, Real.exp (-(y * p x)) * k x ∂μ) (∫ x, Real.exp (-(y * p x)) * (-(p x * k x)) ∂μ) y := by
  have hb : ∀ {y : ℝ}, 0 ≤ y → ∀ x, Real.exp (-(y * p x)) ≤ 1 := fun hy x =>
    Real.exp_le_one_iff.2 (by have := mul_nonneg hy (hp0 x).le; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi 0) (bound := fun _ => P * K)
    (F := fun y x => Real.exp (-(y * p x)) * k x) (F' := fun y x => Real.exp (-(y * p x)) * (-(p x * k x)))
    (Ioi_mem_nhds hy) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · exact Eventually.of_forall fun y => (by fun_prop : Measurable _).aestronglyMeasurable
  · refine kernel_integrable (by fun_prop) (C := K) fun x => ?_
    rw [abs_mul, Real.abs_exp]
    calc _ ≤ 1 * |k x| := mul_le_mul_of_nonneg_right (hb hy.le x) (abs_nonneg _)
      _ ≤ K := by simpa using hK x
  · exact (by fun_prop : Measurable _).aestronglyMeasurable
  · refine Eventually.of_forall fun x y hy => ?_
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_neg, abs_mul, abs_of_pos (hp0 x)]
    calc _ ≤ 1 * (p x * |k x|) :=
          mul_le_mul_of_nonneg_right (hb (le_of_lt hy) x) (mul_nonneg (hp0 x).le (abs_nonneg _))
      _ ≤ P * K := by
          rw [one_mul]
          exact mul_le_mul (hP x) (hK x) (abs_nonneg _) ((hp0 x).le.trans (hP x))
  · refine Eventually.of_forall fun x y _ => ?_
    have h := (((hasDerivAt_id y).mul_const (p x)).neg.exp).mul_const (k x)
    refine h.congr_deriv ?_
    simp only [id_eq, Pi.neg_apply]
    ring

/-- The shape of `y ↦ ∫ exp (-y p) k`, for a bounded `k` with integral zero that is positive where `p < p₀` and
negative where `p > p₀`. -/
theorem kernel_unimodal (hp : Measurable p) (hk : Measurable k) (hp0 : ∀ x, 0 < p x) (hP : ∀ x, p x ≤ P)
    (hK : ∀ x, |k x| ≤ K) (hint : ∫ x, k x ∂μ = 0) (hsign : ∀ x, 0 ≤ (p₀ - p x) * k x)
    (hne : μ {x | 0 < (p₀ - p x) * k x} ≠ 0) :
    ContinuousOn (fun y => ∫ x, Real.exp (-(y * p x)) * k x ∂μ) (Ici 0) ∧
    (∀ y, 0 < y → 0 < ∫ x, Real.exp (-(y * p x)) * k x ∂μ) ∧
    ∃ m, 0 < m ∧ StrictMonoOn (fun y => ∫ x, Real.exp (-(y * p x)) * k x ∂μ) (Icc 0 m) ∧
      StrictAntiOn (fun y => ∫ x, Real.exp (-(y * p x)) * k x ∂μ) (Ici m) ∧
      (∀ y, 0 < y → y < m → 0 < deriv (fun y => ∫ x, Real.exp (-(y * p x)) * k x ∂μ) y) ∧
      ∀ y, m < y → deriv (fun y => ∫ x, Real.exp (-(y * p x)) * k x ∂μ) y < 0 := by
  have hb : ∀ {y : ℝ}, 0 ≤ y → ∀ x, Real.exp (-(y * p x)) ≤ 1 := fun hy x =>
    Real.exp_le_one_iff.2 (by have := mul_nonneg hy (hp0 x).le; linarith)
  have hbd : ∀ {f : Ω → ℝ} {C : ℝ}, (∀ x, |f x| ≤ C) → ∀ {y : ℝ}, 0 ≤ y → ∀ x, |Real.exp (-(y * p x)) * f x| ≤ C := by
    intro f C hf y hy x
    rw [abs_mul, Real.abs_exp]
    calc _ ≤ 1 * |f x| := mul_le_mul_of_nonneg_right (hb hy x) (abs_nonneg _)
      _ ≤ C := by simpa using hf x
  have hpk : ∀ x, |-(p x * k x)| ≤ P * K := fun x => by
    rw [abs_neg, abs_mul, abs_of_pos (hp0 x)]
    exact mul_le_mul (hP x) (hK x) (abs_nonneg _) ((hp0 x).le.trans (hP x))
  have hF := kernel_continuousOn (μ := μ) hp hk hp0 hK
  have hpos : ∀ y, 0 < y → 0 < ∫ x, Real.exp (-(y * p x)) * k x ∂μ := by
    intro y hy
    have h1 : ∫ x, Real.exp (-(y * p x)) * k x ∂μ = ∫ x, (Real.exp (-(y * p x)) - Real.exp (-(y * p₀))) * k x ∂μ := by
      have : ∀ x, (Real.exp (-(y * p x)) - Real.exp (-(y * p₀))) * k x =
          Real.exp (-(y * p x)) * k x - Real.exp (-(y * p₀)) * k x := fun x => by ring
      simp_rw [this]
      rw [integral_sub (kernel_integrable (by fun_prop) (hbd hK hy.le))
        ((kernel_integrable hk hK).const_mul _), integral_const_mul, hint]
      ring
    rw [h1]
    have hnn : ∀ x, 0 ≤ (Real.exp (-(y * p x)) - Real.exp (-(y * p₀))) * k x := by
      intro x
      rcases lt_trichotomy (p x) p₀ with h | h | h
      · have hk0 : 0 ≤ k x := nonneg_of_mul_nonneg_right (hsign x) (sub_pos.2 h)
        exact mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))) hk0
      · simp [h]
      · have hk0 : k x ≤ 0 := by
          by_contra h'
          nlinarith [hsign x, mul_pos (sub_pos.2 h) (not_le.1 h')]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 (by nlinarith))) hk0
    have hi : Integrable (fun x => (Real.exp (-(y * p x)) - Real.exp (-(y * p₀))) * k x) μ := by
      have : (fun x => (Real.exp (-(y * p x)) - Real.exp (-(y * p₀))) * k x) =
          fun x => Real.exp (-(y * p x)) * k x - Real.exp (-(y * p₀)) * k x := by ext x; ring
      rw [this]
      exact (kernel_integrable (by fun_prop) (hbd hK hy.le)).sub ((kernel_integrable hk hK).const_mul _)
    rw [integral_pos_iff_support_of_nonneg hnn hi]
    refine (pos_iff_ne_zero.2 hne).trans_le (measure_mono fun x hx => ?_)
    have hx : 0 < (p₀ - p x) * k x := hx
    have hk0 : k x ≠ 0 := fun h => by simp [h] at hx
    have hp1 : p x ≠ p₀ := fun h => by simp [h] at hx
    refine mul_ne_zero (sub_ne_zero.2 fun h => hp1 ?_) hk0
    have := Real.exp_injective h
    exact mul_left_cancel₀ hy.ne' (neg_injective this)
  refine ⟨hF, hpos, ?_⟩
  refine unimodal_of_deriv (e := fun y => Real.exp (-(y * p₀)))
    (D := fun y => ∫ x, Real.exp (y * (p₀ - p x)) * (-(p x * k x)) ∂μ) hF (fun y hy => ?_)
    (fun y => Real.exp_pos _) ?_ ?_ (by simpa using hint) hpos ?_
  · convert kernel_hasDerivAt (μ := μ) hp hk hp0 hP hK hy using 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  · intro y hy z hz hyz
    have hbound : ∀ {y : ℝ}, 0 ≤ y → ∀ x, |Real.exp (y * (p₀ - p x)) * (-(p x * k x))| ≤ Real.exp (y * p₀) * (P * K) := by
      intro y hy x
      have : Real.exp (y * (p₀ - p x)) * (-(p x * k x)) =
          Real.exp (y * p₀) * (Real.exp (-(y * p x)) * (-(p x * k x))) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [this, abs_mul, Real.abs_exp]
      exact mul_le_mul_of_nonneg_left (hbd hpk hy x) (Real.exp_pos _).le
    have hiy : Integrable (fun x => Real.exp (y * (p₀ - p x)) * (-(p x * k x))) μ :=
      kernel_integrable (by fun_prop) (hbound (le_of_lt hy))
    have hiz : Integrable (fun x => Real.exp (z * (p₀ - p x)) * (-(p x * k x))) μ :=
      kernel_integrable (by fun_prop) (hbound (le_of_lt hz))
    rw [← sub_pos, ← integral_sub hiy hiz]
    have hform : ∀ x, Real.exp (y * (p₀ - p x)) * (-(p x * k x)) - Real.exp (z * (p₀ - p x)) * (-(p x * k x)) =
        p x * ((Real.exp (z * (p₀ - p x)) - Real.exp (y * (p₀ - p x))) * k x) := fun x => by ring
    have hstep : ∀ x, 0 ≤ (Real.exp (z * (p₀ - p x)) - Real.exp (y * (p₀ - p x))) * k x := by
      intro x
      rcases lt_trichotomy (p x) p₀ with h | h | h
      · have hk0 : 0 ≤ k x := nonneg_of_mul_nonneg_right (hsign x) (sub_pos.2 h)
        exact mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))) hk0
      · simp [h]
      · have hk0 : k x ≤ 0 := by
          by_contra h'
          nlinarith [hsign x, mul_pos (sub_pos.2 h) (not_le.1 h')]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 (by nlinarith))) hk0
    have hi := hiy.sub hiz
    have hfun : ((fun x => Real.exp (y * (p₀ - p x)) * (-(p x * k x))) - fun x => Real.exp (z * (p₀ - p x)) * (-(p x * k x))) =
        fun x => p x * ((Real.exp (z * (p₀ - p x)) - Real.exp (y * (p₀ - p x))) * k x) := funext hform
    rw [hfun] at hi
    simp_rw [hform]
    rw [integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (hp0 x).le (hstep x)) hi]
    refine (pos_iff_ne_zero.2 hne).trans_le (measure_mono fun x hx => ?_)
    have hx : 0 < (p₀ - p x) * k x := hx
    have hk0 : k x ≠ 0 := fun h => by simp [h] at hx
    have hp1 : p₀ - p x ≠ 0 := fun h => by simp [h] at hx
    rw [Function.mem_support]
    refine mul_ne_zero (hp0 x).ne' (mul_ne_zero (sub_ne_zero.2 fun h => ?_) hk0)
    exact hyz.ne' (mul_right_cancel₀ hp1 (Real.exp_injective h))
  · have h1 : ContinuousOn (fun y => Real.exp (y * p₀) * ∫ x, Real.exp (-(y * p x)) * (-(p x * k x)) ∂μ) (Ioi 0) :=
      (by fun_prop : Continuous fun y => Real.exp (y * p₀)).continuousOn.mul
        ((kernel_continuousOn (μ := μ) hp (k := fun x => -(p x * k x)) (by fun_prop) hp0 hpk).mono Ioi_subset_Ici_self)
    refine h1.congr fun y _ => ?_
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  · have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := fun y x => Real.exp (-(y * p x)) * k x) (f := fun _ => (0:ℝ)) (fun _ => K) ?_ ?_ (integrable_const K) ?_
    · simpa using this
    · exact Eventually.of_forall fun y => (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 0] with y hy
      exact Eventually.of_forall fun x => by simpa using hbd hK hy x
    · refine Eventually.of_forall fun x => ?_
      have h : Tendsto (fun y => Real.exp (-(y * p x))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (hp0 x))
      simpa using h.mul_const (k x)

end LittThreshold
