import ZeilbergerUnfairBet.Threshold.MainA

/-!
# The main term is the function `gap`
-/

open MeasureTheory Set Filter Topology

namespace LittThreshold

variable {g T2 s : ℝ}

/-- The main term with powers in place of exponentials. -/
noncomputable def disc (g T2 s : ℝ) (N : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ u, (((1 + 4 * s / (T2 + (1 + g) ^ 2 * u ^ 2))⁻¹) ^ (N + 1) -
    ((1 + 4 * s / (T2 + (1 - g) ^ 2 * u ^ 2))⁻¹) ^ (N + 1)) ∂cauchy

/-- The real function on the lower line. -/
noncomputable def Fr (T2 s : ℝ) (N : ℕ) (x : ℝ) : ℝ := 1 - ((1 + 4 * s / (T2 + 4 * x ^ 2))⁻¹) ^ (N + 1)

theorem FF_low (N : ℕ) (x : ℝ) (hT : 0 < T2) : FF g T2 s N (x - (g / 2 : ℝ) * Complex.I) = Fr T2 s N x := by
  have e : DD g T2 (x - (g / 2 : ℝ) * Complex.I) = ((x ^ 2 + T2 / 4 : ℝ) : ℂ) := by
    rw [DD]; push_cast; ring
  rw [FF, e, Fr]; push_cast
  congr 4
  have h1 : ((x:ℂ) ^ 2 + T2 / 4) ≠ 0 := by
    have : ((x ^ 2 + T2 / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    push_cast at this; exact this
  have h2 : ((T2:ℂ) + 4 * x ^ 2) ≠ 0 := by
    have : ((T2 + 4 * x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    push_cast at this; exact this
  field_simp; ring

theorem Fr_nonneg (hT : 0 < T2) (hs : 0 < s) (N : ℕ) (x : ℝ) : 0 ≤ Fr T2 s N x ∧ Fr T2 s N x ≤ 1 := by
  have h1 : (1:ℝ) ≤ 1 + 4 * s / (T2 + 4 * x ^ 2) := le_add_of_nonneg_right (by positivity)
  have h2 : (1 + 4 * s / (T2 + 4 * x ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : 0 ≤ (1 + 4 * s / (T2 + 4 * x ^ 2))⁻¹ := inv_nonneg.2 (by linarith)
  exact ⟨sub_nonneg.2 (pow_le_one₀ h3 h2), sub_le_self _ (pow_nonneg h3 _)⟩

theorem Fr_meas (N : ℕ) : Measurable (Fr T2 s N) := by unfold Fr; fun_prop

/-- One half of the lower line. -/
theorem half_line (hT : 0 < T2) (hs : 0 < s) (N : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Fr T2 s N x * (a / (x ^ 2 + a ^ 2))) ∧
    ∫ x : ℝ, Fr T2 s N x * (a / (x ^ 2 + a ^ 2)) = ∫ u, Fr T2 s N (a * u) ∂cauchy := by
  have e : ∀ u : ℝ, a * (Fr T2 s N (a * u) * (a / ((a * u) ^ 2 + a ^ 2))) = (1 + u ^ 2)⁻¹ * Fr T2 s N (a * u) := by
    intro u
    have : 1 + u ^ 2 ≠ 0 := by positivity
    have h2 : (a * u) ^ 2 + a ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hi : Integrable fun u : ℝ => (1 + u ^ 2)⁻¹ * Fr T2 s N (a * u) := by
    refine integrable_inv_one_add_sq.mono' (((by fun_prop : Measurable fun u : ℝ => (1 + u ^ 2)⁻¹).mul
      ((Fr_meas N).comp (measurable_const_mul a))).aestronglyMeasurable) (Eventually.of_forall fun u => ?_)
    obtain ⟨h1, h2⟩ := Fr_nonneg hT hs N (a * u)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) h2
  constructor
  · have h1 : Integrable fun u : ℝ => Fr T2 s N (a * u) * (a / ((a * u) ^ 2 + a ^ 2)) := by
      refine (hi.const_mul a⁻¹).congr (Eventually.of_forall fun u => ?_)
      simp only; rw [← e u, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    exact (integrable_comp_mul_left_iff (fun x : ℝ => Fr T2 s N x * (a / (x ^ 2 + a ^ 2))) ha.ne').1 h1
  · have h := Measure.integral_comp_mul_left (fun x : ℝ => Fr T2 s N x * (a / (x ^ 2 + a ^ 2))) a
    rw [abs_of_pos (inv_pos.2 ha), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ha.ne'] at h
    rw [← h, integral_cauchy, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => e u)

/-- The integral of the main term. -/
theorem main_integral (h : Par g T2 s) (N : ℕ) :
    ∫ τ : ℝ, FF g T2 s N τ * wgt τ = -(Real.pi * Complex.I) * disc g T2 s N := by
  have hT : 0 < T2 := by have := h.hT; nlinarith [sq_nonneg g]
  have hs := h.hs
  have hg0 := h.g0
  have hg1 := h.g1
  have h1 := integral_line (f := fun z => FF g T2 s N z * ww z) (h := g / 2) (C := (N + 1) * s * (2 / (1 - g)))
    (by linarith) (prod_diff h N) (fun z a b hz => by
      refine (prod_bound h N a b).trans ?_
      rw [div_eq_mul_inv]
      have hz2 : 0 < z.re ^ 2 := by rw [← sq_abs]; positivity
      have : 0 < 1 - g := by linarith
      have hz3 : z.re ^ 2 ≤ z.re ^ 2 + (T2 - g ^ 2) / 4 := by have := h.hT; linarith
      refine mul_le_mul_of_nonneg_left (inv_anti₀ hz2 hz3) ?_
      positivity)
    (by simpa using prod_integrable h N le_rfl (by linarith)) (prod_integrable h N (by linarith) le_rfl)
  simp only [ww_real] at h1
  rw [h1]
  set a := (1 + g) / 2 with ha
  set b := (1 - g) / 2 with hb
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  obtain ⟨i1, e1⟩ := half_line hT hs N ha0
  obtain ⟨i2, e2⟩ := half_line hT hs N hb0
  have hI := prod_integrable h N (show 0 ≤ g / 2 by linarith) le_rfl
  set f : ℝ → ℂ := fun x => FF g T2 s N (x - (g / 2 : ℝ) * Complex.I) * ww (x - (g / 2 : ℝ) * Complex.I) with hf
  have hsym : ∀ x : ℝ, f x + f (-x) = Complex.I * ((Fr T2 s N x * (a / (x ^ 2 + a ^ 2)) - Fr T2 s N x * (b / (x ^ 2 + b ^ 2)) : ℝ) : ℂ) := by
    intro x
    have hF : Fr T2 s N (-x) = Fr T2 s N x := by simp [Fr]
    simp only [hf]
    rw [FF_low N x hT, FF_low N (-x) hT, hF]
    have w1 : ∀ x : ℝ, ww (x - (g / 2 : ℝ) * Complex.I) = 1 / 2 * ((x - a * Complex.I)⁻¹ + (x + b * Complex.I)⁻¹) := by
      intro x
      have q1 : (x:ℂ) - (g / 2 : ℝ) * Complex.I - Complex.I / 2 = x - a * Complex.I := by rw [ha]; push_cast; ring
      have q2 : (x:ℂ) - (g / 2 : ℝ) * Complex.I + Complex.I / 2 = x + b * Complex.I := by rw [hb]; push_cast; ring
      rw [ww, q1, q2]
    rw [w1, w1]
    have n1 : ∀ x c : ℝ, 0 < c → (x:ℂ) - c * Complex.I ≠ 0 := fun x c hc h => by
      have := congrArg Complex.im h; simp at this; linarith
    have n2 : ∀ x c : ℝ, 0 < c → (x:ℂ) + c * Complex.I ≠ 0 := fun x c hc h => by
      have := congrArg Complex.im h; simp at this; linarith
    have p1 : ∀ c : ℝ, 0 < c → ((x:ℂ) - c * Complex.I)⁻¹ + (((-x : ℝ) : ℂ) - c * Complex.I)⁻¹ =
        2 * Complex.I * ((c / (x ^ 2 + c ^ 2) : ℝ) : ℂ) := by
      intro c hc
      have h3 : ((x:ℂ) ^ 2 + c ^ 2) ≠ 0 := by
        have : ((x ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
        push_cast at this; exact this
      have h4 : ((x:ℂ) - c * Complex.I) * (((-x : ℝ) : ℂ) - c * Complex.I) = -((x:ℂ) ^ 2 + c ^ 2) := by
        push_cast; linear_combination ((c:ℂ) ^ 2) * Complex.I_sq
      rw [inv_add_inv (n1 x c hc) (n1 (-x) c hc), h4]
      push_cast
      field_simp; ring
    have p2 : ((x:ℂ) + b * Complex.I)⁻¹ + (((-x : ℝ) : ℂ) + b * Complex.I)⁻¹ =
        -(2 * Complex.I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ)) := by
      rw [← p1 b hb0]
      have q1 : ((x:ℂ) + b * Complex.I) = -(((-x : ℝ) : ℂ) - b * Complex.I) := by push_cast; ring
      have q2 : (((-x : ℝ) : ℂ) + b * Complex.I) = -((x:ℂ) - b * Complex.I) := by push_cast; ring
      rw [q1, q2, inv_neg, inv_neg]; ring
    push_cast at p1 p2 ⊢
    linear_combination (1 / 2 * (Fr T2 s N x : ℂ)) * (p1 a ha0) + (1 / 2 * (Fr T2 s N x : ℂ)) * p2
  have h2 : ∫ x : ℝ, f x = 1 / 2 * ∫ x : ℝ, (f x + f (-x)) := by
    rw [integral_add hI hI.comp_neg, integral_neg_eq_self f]; ring
  rw [h2]
  simp_rw [hsym]
  rw [integral_const_mul, integral_complex_ofReal, integral_sub i1 i2, e1, e2, disc]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have pint : ∀ c : ℝ, Integrable (fun u : ℝ => ((1 + 4 * s / (T2 + c ^ 2 * u ^ 2))⁻¹) ^ (N + 1)) cauchy := by
    intro c
    refine kernel_integrable (by fun_prop) (C := 1) fun u => ?_
    have h1 : (1:ℝ) ≤ 1 + 4 * s / (T2 + c ^ 2 * u ^ 2) := le_add_of_nonneg_right (by positivity)
    have h3 : 0 ≤ (1 + 4 * s / (T2 + c ^ 2 * u ^ 2))⁻¹ := inv_nonneg.2 (by linarith)
    rw [abs_of_nonneg (pow_nonneg h3 _)]
    exact pow_le_one₀ h3 (inv_le_one_of_one_le₀ h1)
  have fr : ∀ c : ℝ, ∫ u, Fr T2 s N (c / 2 * u) ∂cauchy =
      Real.pi - ∫ u, ((1 + 4 * s / (T2 + c ^ 2 * u ^ 2))⁻¹) ^ (N + 1) ∂cauchy := by
    intro c
    have : ∀ u : ℝ, Fr T2 s N (c / 2 * u) = 1 - ((1 + 4 * s / (T2 + c ^ 2 * u ^ 2))⁻¹) ^ (N + 1) := fun u => by
      rw [Fr, show 4 * (c / 2 * u) ^ 2 = c ^ 2 * u ^ 2 by ring]
    simp_rw [this]
    rw [integral_sub (integrable_const _) (pint c), integral_cauchy_const, mul_one]
  rw [ha, hb, fr, fr, integral_sub (pint _) (pint _)]
  push_cast
  field_simp; ring

end LittThreshold
