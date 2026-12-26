import Mathlib

open Complex ComplexConjugate Set

namespace LensShearTen

/-- `ζ` solves `ζ = arcsin (k / conj ζ) + ω + α conj ζ` with the arcsine in the open strip
`|Re| < π / 2`. -/
def Bright (k : ℝ) (α ω ζ : ℂ) : Prop :=
  ∃ s : ℂ, |s.re| < Real.pi / 2 ∧ sin s = k / conj ζ ∧ ζ = s + ω + α * conj ζ

namespace G

end G

open G

/-- Outside the closed ellipse with foci `±k` and axes in ratio `40 : 1`. -/
def Outside (k : ℝ) (ζ : ℂ) : Prop :=
  1 < ζ.re ^ 2 / (k ^ 2 * (1600 / 1599)) + ζ.im ^ 2 / (k ^ 2 * (1 / 1599))

/-- Ten solutions of the lens equation with shear, all outside the galaxy. -/
theorem ten_bright_images : ∃ F : Finset ℂ, F.card = 10 ∧
    ∀ ζ ∈ F, Bright 2.028 (-0.132) (0.927 * I) ζ ∧ Outside 2.028 ζ := by
  sorry

/-- The bound of eight in Conjecture 4.1 (ii) fails. -/
theorem not_at_most_eight : ¬ ∀ (k : ℝ) (α ω : ℂ), 0 < k → ‖α‖ < 1 →
    {ζ | Bright k α ω ζ}.encard ≤ 8 := by
  sorry

end LensShearTen
