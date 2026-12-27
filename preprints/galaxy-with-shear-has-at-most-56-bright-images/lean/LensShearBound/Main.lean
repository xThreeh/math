import LensShearBound.Exit

/-!
# An isothermal elliptical lens with shear has at most 56 bright images

The images of a point source at `ω` are the solutions `ζ ≠ 0` of
`ζ = arcsin (k / conj ζ) + ω + α conj ζ`, with the principal branch of the arcsine
(Khavinson and Lundberg, arXiv:0908.3310, Section 4). For a shear `|α| < 1` there are at most 56.
-/

open Complex ComplexConjugate Set

namespace LensShearBound

/-- `ζ` solves `ζ = arcsin (k / conj ζ) + ω + α conj ζ` with the arcsine in the open strip
`|Re| < π / 2`. -/
def Bright (k : ℝ) (α ω ζ : ℂ) : Prop :=
  ∃ s : ℂ, |s.re| < Real.pi / 2 ∧ sin s = k / conj ζ ∧ ζ = s + ω + α * conj ζ

theorem encard_bright_le {k : ℝ} {α : ℂ} (hk : 0 < k) (hα : ‖α‖ < 1) (ω : ℂ) :
    {ζ | ζ ≠ 0 ∧ Bright k α ω ζ}.encard ≤ 56 := by
  have hk' : 0 < k * (1 - normSq α) := by
    refine mul_pos hk ?_
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg α]
  have hkc : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  refine le_trans ?_ (encard_strip_le (β := conj α) hk' (by rwa [norm_conj])
    (-(conj ω + conj α * ω)))
  have key : ∀ ζ, ζ ≠ 0 ∧ Bright k α ω ζ → |(ζ - ω - α * conj ζ).re| < Real.pi / 2 ∧
      sin (ζ - ω - α * conj ζ) = k / conj ζ := by
    rintro ζ ⟨-, s, h1, h2, h3⟩
    have : ζ - ω - α * conj ζ = s := by linear_combination h3
    rw [this]; exact ⟨h1, h2⟩
  refine encard_le_encard_of_injOn (f := fun ζ => ζ - ω - α * conj ζ) ?_ ?_
  · intro ζ hζ
    obtain ⟨h1, h2⟩ := key ζ hζ
    have hc : conj ζ ≠ 0 := by simpa using hζ.1
    have hs : sin (ζ - ω - α * conj ζ) ≠ 0 := by rw [h2]; exact div_ne_zero hkc hc
    refine ⟨⟨h1, fun h => hs ?_⟩, ?_⟩
    · have h : ζ - ω - α * conj ζ = 0 := h
      rw [h, sin_zero]
    · simp only [h2]
      have h4 : ((k * (1 - normSq α) : ℝ) : ℂ) / (k / conj ζ) = (1 - α * conj α) * conj ζ := by
        rw [mul_conj]; push_cast; field_simp
      rw [h4]
      simp only [map_sub, map_mul, conj_conj]; ring
  · intro ζ hζ ζ' hζ' h
    have h1 := (key ζ hζ).2
    have h2 := (key ζ' hζ').2
    have h : ζ - ω - α * conj ζ = ζ' - ω - α * conj ζ' := h
    rw [h, h2] at h1
    have hc : conj ζ ≠ 0 := by simpa using hζ.1
    have hc' : conj ζ' ≠ 0 := by simpa using hζ'.1
    have h3 : conj ζ = conj ζ' := by
      rw [div_eq_div_iff hc' hc] at h1; exact mul_left_cancel₀ hkc h1
    exact (starRingEnd ℂ).injective h3

end LensShearBound

#print axioms LensShearBound.encard_bright_le
