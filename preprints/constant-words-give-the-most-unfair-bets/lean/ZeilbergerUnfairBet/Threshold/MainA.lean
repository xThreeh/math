import ZeilbergerUnfairBet.Threshold.Contour

/-!
# The main term is the function `gap`
-/

open MeasureTheory Set Filter Topology

namespace LittThreshold

/-- The parameters of the main term. -/
structure Par (g T2 s : ℝ) : Prop where
  g0 : 0 ≤ g
  g1 : g < 1
  hT : g ^ 2 < T2
  hs : 0 < s

variable {g T2 s : ℝ}

/-- `(z + i g / 2) ^ 2 + T² / 4`. -/
noncomputable def DD (g T2 : ℝ) (z : ℂ) : ℂ := (z + Complex.I * g / 2) ^ 2 + T2 / 4

theorem DD_re (z : ℂ) : (DD g T2 z).re = z.re ^ 2 - (z.im + g / 2) ^ 2 + T2 / 4 := by
  simp [DD, sq, Complex.add_re, Complex.mul_re, Complex.mul_im]
  try ring

theorem DD_pos (h : Par g T2 s) {z : ℂ} (h1 : -(g / 2) ≤ z.im) (h2 : z.im ≤ 0) : z.re ^ 2 + (T2 - g ^ 2) / 4 ≤ (DD g T2 z).re := by
  rw [DD_re]
  have := h.hT
  nlinarith [h.g0]

/-- `1 - (1 + s / D) ^ (-(N + 1))`. -/
noncomputable def FF (g T2 s : ℝ) (N : ℕ) (z : ℂ) : ℂ := 1 - ((1 + s / DD g T2 z)⁻¹) ^ (N + 1)

theorem one_le_norm {K : ℂ} (h : 0 ≤ K.re) : 1 ≤ ‖1 + K‖ :=
  (show (1:ℝ) ≤ (1 + K).re by simp [h]).trans (Complex.re_le_norm _)

theorem re_div_nonneg (hs : 0 < s) {D : ℂ} (hD : 0 < D.re) : 0 ≤ ((s:ℂ) / D).re := by
  rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
  exact mul_nonneg hs.le (div_nonneg hD.le (Complex.normSq_nonneg _))

theorem norm_one_sub_pow {w : ℂ} (hw : ‖w‖ ≤ 1) (n : ℕ) : ‖1 - w ^ n‖ ≤ n * ‖1 - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : 1 - w ^ (n + 1) = (1 - w ^ n) + w ^ n * (1 - w) := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow]
    have : ‖w‖ ^ n * ‖1 - w‖ ≤ 1 * ‖1 - w‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hw) (norm_nonneg _)
    push_cast; linarith

theorem FF_norm (h : Par g T2 s) (N : ℕ) {z : ℂ} (h1 : -(g / 2) ≤ z.im) (h2 : z.im ≤ 0) :
    ‖FF g T2 s N z‖ ≤ (N + 1) * (s / (z.re ^ 2 + (T2 - g ^ 2) / 4)) := by
  have hD := DD_pos h h1 h2
  have hκ : 0 < T2 - g ^ 2 := sub_pos.2 h.hT
  have hD0 : 0 < (DD g T2 z).re := by nlinarith [sq_nonneg z.re]
  have hK := re_div_nonneg h.hs hD0
  have h3 := one_le_norm hK
  have hne : 1 + (s:ℂ) / DD g T2 z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h4 : ‖(1 + (s:ℂ) / DD g T2 z)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h3
  refine (norm_one_sub_pow h4 (N + 1)).trans ?_
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h5 : 1 - (1 + (s:ℂ) / DD g T2 z)⁻¹ = (s:ℂ) / DD g T2 z * (1 + (s:ℂ) / DD g T2 z)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hne, sub_mul, inv_mul_cancel₀ hne]; ring
  rw [h5, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg h.hs.le]
  have hs0 := h.hs.le
  calc _ ≤ s / ‖DD g T2 z‖ * 1 := mul_le_mul_of_nonneg_left h4 (div_nonneg hs0 (norm_nonneg _))
    _ ≤ _ := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left h.hs.le (by positivity) (hD.trans (Complex.re_le_norm _))

/-- `z / (z ^ 2 + 1 / 4)`. -/
noncomputable def ww (z : ℂ) : ℂ := 1 / 2 * ((z - Complex.I / 2)⁻¹ + (z + Complex.I / 2)⁻¹)

theorem ww_real (τ : ℝ) : ww τ = wgt τ := by
  have h1 : (τ : ℂ) - Complex.I / 2 ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
  have h2 : (τ : ℂ) + Complex.I / 2 ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
  have h3 : ((τ:ℂ) ^ 2 + 1 / 4) ≠ 0 := by
    have := Complex.ofReal_ne_zero.2 (den_pos τ).ne'
    push_cast at this; exact this
  have h4 : ((τ : ℂ) - Complex.I / 2) * (τ + Complex.I / 2) = (τ:ℂ) ^ 2 + 1 / 4 := by
    linear_combination (-1 / 4 : ℂ) * Complex.I_sq
  rw [ww, wgt, inv_add_inv h1 h2, h4]; push_cast
  field_simp; ring

theorem ww_ne {z : ℂ} (h1 : -(g / 2) ≤ z.im) (h2 : z.im ≤ 0) :
    1 / 2 ≤ ‖z - Complex.I / 2‖ ∧ (1 - g) / 2 ≤ ‖z + Complex.I / 2‖ := by
  constructor
  · have := (neg_le_abs _).trans (Complex.abs_im_le_norm (z - Complex.I / 2))
    simp at this; linarith
  · have := (le_abs_self _).trans (Complex.abs_im_le_norm (z + Complex.I / 2))
    simp at this; linarith

theorem ww_norm (hg0 : 0 ≤ g) (hg : g < 1) {z : ℂ} (h1 : -(g / 2) ≤ z.im) (h2 : z.im ≤ 0) : ‖ww z‖ ≤ 2 / (1 - g) := by
  obtain ⟨a, b⟩ := ww_ne h1 h2
  have hg' : 0 < 1 - g := by linarith
  rw [ww, norm_mul]
  have e1 : ‖(z - Complex.I / 2)⁻¹‖ ≤ 2 := by
    rw [norm_inv]; exact (inv_anti₀ (by norm_num) a).trans (by norm_num)
  have e2 : ‖(z + Complex.I / 2)⁻¹‖ ≤ 2 / (1 - g) := by
    rw [norm_inv]; exact (inv_anti₀ (by positivity) b).trans (by rw [inv_div])
  have e3 : (2:ℝ) ≤ 2 / (1 - g) := by rw [le_div_iff₀ hg']; linarith
  calc _ ≤ ‖(1 / 2 : ℂ)‖ * (‖(z - Complex.I / 2)⁻¹‖ + ‖(z + Complex.I / 2)⁻¹‖) := by gcongr; exact norm_add_le _ _
    _ ≤ 1 / 2 * (2 / (1 - g) + 2 / (1 - g)) := by
        have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [this]; gcongr; linarith
    _ = _ := by ring

theorem prod_diff (h : Par g T2 s) (N : ℕ) :
    DifferentiableOn ℂ (fun z => FF g T2 s N z * ww z) {z | -(g / 2) ≤ z.im ∧ z.im ≤ 0} := by
  rintro z ⟨h1, h2⟩
  have hD := DD_pos h h1 h2
  have hκ : 0 < T2 - g ^ 2 := sub_pos.2 h.hT
  have hD0 : 0 < (DD g T2 z).re := by nlinarith [sq_nonneg z.re]
  have hD1 : DD g T2 z ≠ 0 := fun h0 => by rw [h0] at hD0; simp at hD0
  have hne : 1 + (s:ℂ) / DD g T2 z ≠ 0 := norm_pos_iff.1 (by linarith [one_le_norm (re_div_nonneg h.hs hD0)])
  obtain ⟨a, b⟩ := ww_ne h1 h2
  have a' : z - Complex.I / 2 ≠ 0 := norm_pos_iff.1 (by linarith)
  have b' : z + Complex.I / 2 ≠ 0 := norm_pos_iff.1 (by linarith [h.g1])
  have d1 : DifferentiableAt ℂ (DD g T2) z := by unfold DD; fun_prop
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.mul ?_ ?_
  · exact (differentiableAt_const _).sub ((((differentiableAt_const _).add ((differentiableAt_const _).div d1 hD1)).inv hne).pow _)
  · have e1 : DifferentiableAt ℂ (fun z : ℂ => (z - Complex.I / 2)⁻¹) z := (differentiableAt_id.sub_const _).inv a'
    have e2 : DifferentiableAt ℂ (fun z : ℂ => (z + Complex.I / 2)⁻¹) z := (differentiableAt_id.add_const _).inv b'
    exact (e1.add e2).const_mul (1 / 2)

theorem prod_bound (h : Par g T2 s) (N : ℕ) {z : ℂ} (h1 : -(g / 2) ≤ z.im) (h2 : z.im ≤ 0) :
    ‖FF g T2 s N z * ww z‖ ≤ (N + 1) * s * (2 / (1 - g)) * (z.re ^ 2 + (T2 - g ^ 2) / 4)⁻¹ := by
  rw [norm_mul]
  have := h.g1
  refine (mul_le_mul (FF_norm h N h1 h2) (ww_norm h.g0 h.g1 h1 h2) (norm_nonneg _)
    (by have := h.hs; have hκ : 0 < T2 - g ^ 2 := sub_pos.2 h.hT; positivity)).trans (le_of_eq ?_)
  rw [div_eq_mul_inv]; ring

theorem integrable_sq_add {κ : ℝ} (hκ : 0 < κ) : Integrable fun x : ℝ => (x ^ 2 + κ)⁻¹ := by
  refine (integrable_inv_one_add_sq.const_mul (1 + κ⁻¹)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (1 + κ⁻¹) * (x ^ 2 + κ) = x ^ 2 + κ + κ⁻¹ * x ^ 2 + κ⁻¹ * κ := by ring
  have := inv_mul_cancel₀ hκ.ne'
  have : 0 ≤ κ⁻¹ * x ^ 2 := by positivity
  linarith

theorem prod_integrable (h : Par g T2 s) (N : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ g / 2) :
    Integrable fun x : ℝ => FF g T2 s N (x - v * Complex.I) * ww (x - v * Complex.I) := by
  have him : ∀ x : ℝ, ((x:ℂ) - v * Complex.I).im = -v := fun x => by simp
  have hre : ∀ x : ℝ, ((x:ℂ) - v * Complex.I).re = x := fun x => by simp
  refine ((integrable_sq_add (κ := (T2 - g ^ 2) / 4) (by have := h.hT; linarith)).const_mul ((N + 1) * s * (2 / (1 - g)))).mono' ?_ (Eventually.of_forall fun x => ?_)
  · have := (prod_diff h N).continuousOn.comp_continuous (f := fun x : ℝ => (x:ℂ) - v * Complex.I) (by fun_prop)
      fun x => by simp only [mem_ofPred_eq, him]; constructor <;> linarith
    exact this.aestronglyMeasurable
  · have := prod_bound h N (z := x - v * Complex.I) (by rw [him]; linarith) (by rw [him]; linarith)
    rwa [hre] at this

end LittThreshold
