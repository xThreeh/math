import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.SeparatedMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Complex ComplexConjugate Set

namespace LensShearBound

/-- `ζ` solves `ζ = arcsin (k / conj ζ) + ω + α conj ζ` with the arcsine in the open strip
`|Re| < π / 2`. -/
def Bright (k : ℝ) (α ω ζ : ℂ) : Prop :=
  ∃ s : ℂ, |s.re| < Real.pi / 2 ∧ sin s = k / conj ζ ∧ ζ = s + ω + α * conj ζ

theorem encard_bright_le {k : ℝ} {α : ℂ} (hk : 0 < k) (hα : ‖α‖ < 1) (ω : ℂ) :
    {ζ | ζ ≠ 0 ∧ Bright k α ω ζ}.encard ≤ 56 := by
  sorry

end LensShearBound
