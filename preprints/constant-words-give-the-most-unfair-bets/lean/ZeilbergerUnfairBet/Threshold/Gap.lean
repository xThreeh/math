import ZeilbergerUnfairBet.Threshold.Kernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# The limit of the difference between the probabilities of winning

`gap g T y` is the limit of `δ_n` for a pair of words with parameters `g` and `T`, when `n E / q ^ l` tends to `y`.
-/

open MeasureTheory Set Filter Topology

namespace LittThreshold

/-- The measure with density `1 / (1 + s ^ 2)`, of total mass `π`. -/
noncomputable def cauchy : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (1 + s ^ 2)⁻¹

/-- `(1 / 2) E [exp (-4 y / (T² + (1 + g)² X²)) - exp (-4 y / (T² + (1 - g)² X²))]`, with `X` a Cauchy variable. -/
noncomputable def gap (g T y : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ s, (Real.exp (-(y * (4 / (T ^ 2 + (1 + g) ^ 2 * s ^ 2)))) -
    Real.exp (-(y * (4 / (T ^ 2 + (1 - g) ^ 2 * s ^ 2))))) ∂cauchy

theorem integral_cauchy (f : ℝ → ℝ) : ∫ s, f s ∂cauchy = ∫ s, (1 + s ^ 2)⁻¹ * f s := by
  rw [cauchy, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

instance : IsFiniteMeasure cauchy := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact integrable_inv_one_add_sq.2

theorem integral_cauchy_const (c : ℝ) : ∫ _, c ∂cauchy = Real.pi * c := by
  rw [integral_cauchy, integral_mul_const, integral_univ_inv_one_add_sq]

theorem cauchy_singleton (a : ℝ) : cauchy {a} = 0 :=
  withDensity_absolutelyContinuous _ _ (by simp)

theorem cauchy_Ioi_ne_zero (a : ℝ) : cauchy (Ioi a) ≠ 0 := by
  intro h
  rw [cauchy, withDensity_apply_eq_zero (by fun_prop)] at h
  have : {s : ℝ | ENNReal.ofReal (1 + s ^ 2)⁻¹ ≠ 0} ∩ Ioi a = Ioi a := by
    ext s
    have : (0:ℝ) < (1 + s ^ 2)⁻¹ := by positivity
    simp only [mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun _ => (ENNReal.ofReal_pos.2 this).ne'
  rw [this] at h
  simp at h

/-- The change of scale `s = r u`. -/
theorem integral_cauchy_scale (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ s, f s ∂cauchy = ∫ u, f (r * u) * (r * (1 + u ^ 2) / (1 + r ^ 2 * u ^ 2)) ∂cauchy := by
  rw [integral_cauchy, integral_cauchy]
  have h := Measure.integral_comp_mul_left (fun s => (1 + s ^ 2)⁻¹ * f s) r
  rw [abs_of_pos (inv_pos.2 hr), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hr.ne'] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have h1 : (1 + u ^ 2) ≠ 0 := by positivity
  have h2 : 1 + r ^ 2 * u ^ 2 ≠ 0 := by positivity
  simp only [mul_pow]
  field_simp

theorem ge_and_pos {T b : ℝ} (hT : 0 < T) (s : ℝ) : 0 < T ^ 2 + b ^ 2 * s ^ 2 := by positivity

theorem exp_integrable {T b y : ℝ} (hT : 0 < T) (hy : 0 ≤ y) :
    Integrable (fun s => Real.exp (-(y * (4 / (T ^ 2 + b ^ 2 * s ^ 2))))) cauchy := by
  refine kernel_integrable (by fun_prop) (C := 1) fun s => ?_
  rw [Real.abs_exp]
  exact Real.exp_le_one_iff.2 (by have := ge_and_pos (b := b) hT s; have : 0 ≤ y * (4 / (T ^ 2 + b ^ 2 * s ^ 2)) := by positivity
                                  linarith)

/-- For `T = 1 + g`, the shape of `gap g T`. -/
theorem gap_unimodal {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    ContinuousOn (gap g (1 + g)) (Ici 0) ∧ (∀ y, 0 < y → 0 < gap g (1 + g) y) ∧
    ∃ m, 0 < m ∧ StrictMonoOn (gap g (1 + g)) (Icc 0 m) ∧ StrictAntiOn (gap g (1 + g)) (Ici m) ∧
      (∀ y, 0 < y → y < m → 0 < deriv (gap g (1 + g)) y) ∧ ∀ y, m < y → deriv (gap g (1 + g)) y < 0 := by
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  -- it is enough to write the integral as in `kernel_unimodal`
  suffices h : ∃ G : ℝ → ℝ, EqOn (gap g (1 + g)) (fun y => (2 * Real.pi)⁻¹ * G y) (Ici 0) ∧
      ContinuousOn G (Ici 0) ∧ (∀ y, 0 < y → 0 < G y) ∧
      ∃ m, 0 < m ∧ StrictMonoOn G (Icc 0 m) ∧ StrictAntiOn G (Ici m) ∧ (∀ y, 0 < y → y < m → 0 < deriv G y) ∧
        ∀ y, m < y → deriv G y < 0 by
    obtain ⟨G, he, hc, hp, m, hm, h1, h2, h3, h4⟩ := h
    have hder : ∀ y, 0 < y → deriv (gap g (1 + g)) y = (2 * Real.pi)⁻¹ * deriv G y := fun y hy => by
      rw [Filter.EventuallyEq.deriv_eq (f := fun y => (2 * Real.pi)⁻¹ * G y) (he.eventuallyEq_of_mem (Ici_mem_nhds hy)), deriv_const_mul_field]
    refine ⟨(continuousOn_const.mul hc).congr he, fun y hy => ?_, m, hm, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_,
      fun y hy hym => ?_, fun y hy => ?_⟩
    · rw [he (le_of_lt hy)]; exact mul_pos hpi (hp y hy)
    · rw [he hx.1, he hy.1]; exact mul_lt_mul_of_pos_left (h1 hx hy hxy) hpi
    · rw [he (hm.le.trans hx), he (hm.le.trans hy)]; exact mul_lt_mul_of_pos_left (h2 hx hy hxy) hpi
    · rw [hder y hy]; exact mul_pos hpi (h3 y hy hym)
    · rw [hder y (hm.trans hy)]; exact mul_neg_of_pos_of_neg hpi (h4 y hy)
  have hT : 0 < 1 + g := by linarith
  set lam : ℝ := 4 / (1 + g) ^ 2 with hlam
  have hlam0 : 0 < lam := by positivity
  have hA : ∀ s : ℝ, 4 / ((1 + g) ^ 2 + (1 + g) ^ 2 * s ^ 2) = lam / (1 + s ^ 2) := fun s => by
    rw [hlam]; field_simp
  rcases hg1.eq_or_lt with h1 | h1
  · -- `g = 1`: the second word gives an atom at `s = 0`
    subst h1
    set k : ℝ → ℝ := fun s => if s = 0 then -1 else 1 with hk
    have hkm : Measurable k := Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
    have hae : ∀ f : ℝ → ℝ, ∫ s, f s * k s ∂cauchy = ∫ s, f s ∂cauchy := fun f => by
      refine integral_congr_ae ?_
      have : ∀ᵐ s ∂cauchy, s ≠ 0 := by
        rw [ae_iff]; simpa using cauchy_singleton 0
      filter_upwards [this] with s hs
      simp [hk, hs]
    let μ : Measure ℝ := cauchy + ENNReal.ofReal Real.pi • Measure.dirac 0
    have : IsFiniteMeasure (ENNReal.ofReal Real.pi • (Measure.dirac 0 : Measure ℝ)) :=
      ⟨by simp⟩
    have hμ : ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ s, |f s| ≤ C) →
        ∫ s, f s * k s ∂μ = (∫ s, f s ∂cauchy) - Real.pi * f 0 := by
      rintro f hf ⟨C, hC⟩
      have hb : ∀ s, |f s * k s| ≤ C := fun s => by
        rw [abs_mul]
        have : |k s| = 1 := by simp only [hk]; split_ifs <;> simp
        rw [this, mul_one]; exact hC s
      rw [show μ = cauchy + ENNReal.ofReal Real.pi • Measure.dirac 0 from rfl,
        integral_add_measure (f := fun s => f s * k s) (kernel_integrable (hf.mul hkm) hb)
          (kernel_integrable (hf.mul hkm) hb), hae,
        integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal Real.pi_pos.le]
      simp [hk]; ring
    have hpm : Measurable fun s : ℝ => lam / (1 + s ^ 2) := by fun_prop
    have hple : ∀ s : ℝ, lam / (1 + s ^ 2) ≤ lam := fun s =>
      div_le_self hlam0.le (by nlinarith [sq_nonneg s])
    obtain ⟨a1, a2, a3⟩ := kernel_unimodal (μ := μ) (p := fun s => lam / (1 + s ^ 2)) (k := k) (P := lam) (K := 1)
      (p₀ := lam) hpm hkm (fun s => by positivity) hple (fun s => by simp only [hk]; split_ifs <;> simp)
      (by have := hμ (fun _ => 1) measurable_const ⟨1, by simp⟩
          simp only [one_mul] at this
          rw [this, integral_cauchy_const]; ring)
      (fun s => by
        by_cases hs : s = 0
        · simp [hs]
        · simp only [hk, hs, if_false, mul_one]
          linarith [hple s])
      (by
        have hsub : (Ioi (0:ℝ)) ⊆ {s | 0 < (lam - lam / (1 + s ^ 2)) * k s} := by
          intro s hs
          have hs : (0:ℝ) < s := hs
          simp only [mem_ofPred_eq, hk, hs.ne', if_false, mul_one, sub_pos]
          exact div_lt_self hlam0 (by nlinarith)
        exact fun h => cauchy_Ioi_ne_zero 0 (le_antisymm ((measure_mono hsub).trans ((Measure.le_add_right le_rfl _).trans h.le)) zero_le))
    refine ⟨_, fun y hy => ?_, a1, a2, a3⟩
    have hy : (0:ℝ) ≤ y := hy
    simp only
    rw [hμ (fun s => Real.exp (-(y * (lam / (1 + s ^ 2))))) (by fun_prop) ⟨1, fun s => by
      rw [Real.abs_exp]; exact Real.exp_le_one_iff.2 (by have : 0 ≤ y * (lam / (1 + s ^ 2)) := by positivity
                                                         linarith)⟩, gap]
    congr 1
    rw [integral_sub (exp_integrable hT hy) (exp_integrable hT hy)]
    simp_rw [hA]
    have h4 : ∀ s : ℝ, 4 / (((1:ℝ) + 1) ^ 2 + (1 - 1) ^ 2 * s ^ 2) = lam := fun s => by rw [hlam]; norm_num
    simp_rw [h4]
    rw [integral_cauchy_const]
    simp
  · -- `g < 1`: the change of scale gives one integral
    set r : ℝ := (1 + g) / (1 - g) with hr
    have h1g : 0 < 1 - g := by linarith
    have hr1 : 1 < r := by rw [hr, one_lt_div h1g]; linarith
    have hr0 : 0 < r := by linarith
    set k : ℝ → ℝ := fun u => 1 - r * (1 + u ^ 2) / (1 + r ^ 2 * u ^ 2) with hk
    have hkm : Measurable k := by fun_prop
    have hkf : ∀ u, k u = (r - 1) * (r * u ^ 2 - 1) / (1 + r ^ 2 * u ^ 2) := fun u => by
      have : 1 + r ^ 2 * u ^ 2 ≠ 0 := by positivity
      simp only [hk]; field_simp; ring
    have hkb : ∀ u, |k u| ≤ r := fun u => by
      have h2 : 0 < 1 + r ^ 2 * u ^ 2 := by positivity
      rw [hkf, abs_div, abs_of_pos h2, div_le_iff₀ h2, abs_le]
      constructor <;> nlinarith [sq_nonneg u, mul_nonneg hr0.le (sq_nonneg u), mul_nonneg (sq_nonneg r) (sq_nonneg u),
        mul_nonneg (mul_nonneg hr0.le (sq_nonneg r)) (sq_nonneg u)]
    have hB : ∀ u : ℝ, 4 / ((1 + g) ^ 2 + (1 - g) ^ 2 * (r * u) ^ 2) = lam / (1 + u ^ 2) := fun u => by
      have : (1 - g) ^ 2 * (r * u) ^ 2 = (1 + g) ^ 2 * u ^ 2 := by rw [hr]; field_simp
      rw [this, hA]
    have hform : ∀ y, 0 ≤ y → ∫ u, Real.exp (-(y * (lam / (1 + u ^ 2)))) * k u ∂cauchy =
        ∫ s, (Real.exp (-(y * (4 / ((1 + g) ^ 2 + (1 + g) ^ 2 * s ^ 2)))) -
          Real.exp (-(y * (4 / ((1 + g) ^ 2 + (1 - g) ^ 2 * s ^ 2))))) ∂cauchy := by
      intro y hy
      rw [integral_sub (exp_integrable hT hy) (exp_integrable hT hy),
        integral_cauchy_scale (fun s => Real.exp (-(y * (4 / ((1 + g) ^ 2 + (1 - g) ^ 2 * s ^ 2))))) hr0]
      simp_rw [hA, hB]
      have hle : ∀ u : ℝ, |Real.exp (-(y * (lam / (1 + u ^ 2))))| ≤ 1 := fun u => by
        rw [Real.abs_exp]; exact Real.exp_le_one_iff.2 (by have : 0 ≤ y * (lam / (1 + u ^ 2)) := by positivity
                                                           linarith)
      rw [← integral_sub (kernel_integrable (by fun_prop) hle)]
      · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only [hk]; ring
      · refine kernel_integrable (by fun_prop) (C := 1 + r) fun u => ?_
        rw [abs_mul]
        have h3 : |r * (1 + u ^ 2) / (1 + r ^ 2 * u ^ 2)| ≤ 1 + r := by
          have : r * (1 + u ^ 2) / (1 + r ^ 2 * u ^ 2) = 1 - k u := by simp [hk]
          rw [this]
          have := abs_le.1 (hkb u)
          rw [abs_le]; constructor <;> linarith
        calc _ ≤ 1 * (1 + r) := mul_le_mul (hle u) h3 (abs_nonneg _) zero_le_one
          _ = 1 + r := one_mul _
    obtain ⟨a1, a2, a3⟩ := kernel_unimodal (μ := cauchy) (p := fun u => lam / (1 + u ^ 2)) (k := k) (P := lam) (K := r)
      (p₀ := lam / (1 + 1 / r)) (by fun_prop) hkm (fun u => by positivity)
      (fun u => div_le_self hlam0.le (by nlinarith [sq_nonneg u])) hkb
      (by have := hform 0 le_rfl; simpa using this)
      (fun u => by
        have h2 : lam / (1 + 1 / r) - lam / (1 + u ^ 2) = lam * (r * u ^ 2 - 1) / ((r + 1) * (1 + u ^ 2)) := by
          field_simp; ring
        rw [h2, hkf, div_mul_div_comm]
        have : lam * (r * u ^ 2 - 1) * ((r - 1) * (r * u ^ 2 - 1)) = lam * (r - 1) * (r * u ^ 2 - 1) ^ 2 := by ring
        rw [this]
        have : 0 ≤ r - 1 := by linarith
        positivity)
      (by
        have hsub : (Ioi (1:ℝ)) ⊆ {u | 0 < (lam / (1 + 1 / r) - lam / (1 + u ^ 2)) * k u} := by
          intro u hu
          have hu : (1:ℝ) < u := hu
          have h2 : lam / (1 + 1 / r) - lam / (1 + u ^ 2) = lam * (r * u ^ 2 - 1) / ((r + 1) * (1 + u ^ 2)) := by
            field_simp; ring
          have h3 : 0 < r * u ^ 2 - 1 := by nlinarith
          have h4 : 0 < r - 1 := by linarith
          simp only [mem_ofPred_eq]
          rw [h2, hkf]
          positivity
        exact fun h => cauchy_Ioi_ne_zero 1 (measure_mono_null hsub h))
    refine ⟨_, fun y hy => ?_, a1, a2, a3⟩
    simp only
    rw [hform y hy, gap]

end LittThreshold
