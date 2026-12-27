import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

section

open scoped RealInnerProductSpace

open Submodule

namespace IgnatowskyN1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear isometry of space acting on spacetime, time untouched. -/
def act (R : E ≃ₗᵢ[ℝ] E) (p : ℝ × E) : ℝ × E := (p.1, R p.2)

/-- The hypotheses of Ignatowsky's theorem in dimension n+1; see the module docstring. -/
structure Family (D : Set E) (Λ : E → (ℝ × E) →ₗ[ℝ] (ℝ × E)) : Prop where
  zero_mem : (0 : E) ∈ D
  map_zero : Λ 0 = LinearMap.id
  origin : ∀ v ∈ D, ∀ t : ℝ, (Λ v (t, t • v)).2 = 0
  iso_mem : ∀ R : E ≃ₗᵢ[ℝ] E, ∀ v ∈ D, R v ∈ D
  isotropy : ∀ R : E ≃ₗᵢ[ℝ] E, ∀ v ∈ D, ∀ p : ℝ × E, Λ (R v) (act R p) = act R (Λ v p)
  reciprocity : ∀ v ∈ D, ∀ p : ℝ × E, Λ v (Λ (-v) p) = p
  closed : ∀ v ∈ D, ∀ r : ℝ, r • v ∈ D → ∃ w ∈ D, ∀ p : ℝ × E, Λ v (Λ (r • v) p) = Λ w p
  orthochronous : ∀ v ∈ D, 0 < (Λ v (1, 0)).1
  transverse : ∀ v ∈ D, ∀ w : E, ⟪v, w⟫ = 0 → 0 ≤ ⟪(Λ v (0, w)).2, w⟫

/-- The boost with constant `K` and velocity `v`. -/
noncomputable def boost (K : ℝ) (v : E) (p : ℝ × E) : ℝ × E :=
  (1 / Real.sqrt (1 - K * ‖v‖ ^ 2) * (p.1 - K * ⟪v, p.2⟫),
   p.2 + ((1 / Real.sqrt (1 - K * ‖v‖ ^ 2) - 1) / ‖v‖ ^ 2 * ⟪v, p.2⟫
     - 1 / Real.sqrt (1 - K * ‖v‖ ^ 2) * p.1) • v)

/-- **Ignatowsky's theorem in dimension n+1.** -/
theorem ignatowsky {D : Set E} {Λ : E → (ℝ × E) →ₗ[ℝ] (ℝ × E)} (hF : Family D Λ) :
    ∃ K : ℝ, ∀ v ∈ D, 0 < 1 - K * ‖v‖ ^ 2 ∧ ∀ p, Λ v p = boost K v p := by
  sorry

/-- The Galilean transformations `(t, x) ↦ (t, x - t v)`. -/
def galilei (v : E) : (ℝ × E) →ₗ[ℝ] (ℝ × E) where
  toFun p := (p.1, p.2 - p.1 • v)
  map_add' p q := by ext <;> simp [add_smul]; abel
  map_smul' c p := by ext <;> simp [smul_sub, smul_smul]

/-- The hypotheses are not contradictory: the Galilean family on all velocities satisfies them. -/
theorem galilei_family : Family (Set.univ : Set E) galilei := by
  sorry

end IgnatowskyN1

end

section

open scoped RealInnerProductSpace

namespace IgnatowskyN1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Ignatowsky's theorem with the sign**: one constant `K ≥ 0` (Galileo for `K = 0`,
Lorentz with `c = 1/√K` for `K > 0`). -/
theorem ignatowsky_nonneg {D : Set E} {Λ : E → (ℝ × E) →ₗ[ℝ] (ℝ × E)} (hF : Family D Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ D, 0 < 1 - K * ‖v‖ ^ 2 ∧ ∀ p, Λ v p = boost K v p := by
  sorry

end IgnatowskyN1

end
