import IgnatowskyN1.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The sign of Ignatowsky's constant

With the same hypotheses, `K ≥ 0` as soon as some admissible velocity is nonzero. For `K < 0` each
boost acts on the plane spanned by `(1, 0)` and `(0, v)` as a rotation by `θ = arctan √(-K ‖v‖²)`;
collinear closure lets `Λ v` be composed with itself any number of times, the time coefficient of
the `m`-th power is `cos (m θ)`, and for `m = ⌈π / (2θ)⌉` it is not positive, against
orthochrony (the Archimedean property of `ℝ` gives such an `m`).
-/

open scoped RealInnerProductSpace

namespace IgnatowskyN1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A boost on the plane spanned by `(1, 0)` and `(0, v)`. -/
lemma boost_line (K : ℝ) {v : E} (hv : v ≠ 0) (t c : ℝ) :
    boost K v (t, c • v) = (1 / √(1 - K * ‖v‖ ^ 2) * (t - K * (c * ‖v‖ ^ 2)),
      (1 / √(1 - K * ‖v‖ ^ 2) * (c - t)) • v) := by
  have hn : ‖v‖ ^ 2 ≠ 0 := by have := norm_pos_iff.mpr hv; positivity
  have hi : ⟪v, c • v⟫ = c * ‖v‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [boost, hi]
  refine Prod.ext rfl ?_
  dsimp only
  rw [← add_smul]
  congr 1
  field_simp
  ring

lemma boost_one_zero (K : ℝ) (w : E) :
    boost K w (1, 0) = (1 / √(1 - K * ‖w‖ ^ 2), (-(1 / √(1 - K * ‖w‖ ^ 2))) • w) := by
  ext <;> simp [boost]

theorem nonneg_of_boost {D : Set E} {Λ : E → (ℝ × E) →ₗ[ℝ] (ℝ × E)} (hF : Family D Λ) {K : ℝ}
    (hK : ∀ u ∈ D, ∀ p, Λ u p = boost K u p) {v : E} (hv : v ∈ D) (hv0 : v ≠ 0) : 0 ≤ K := by
  by_contra hneg
  push Not at hneg
  have hn : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.mpr hv0; positivity
  have hpos : 0 < -K * ‖v‖ ^ 2 := by nlinarith
  set α := √(-K * ‖v‖ ^ 2) with hα
  have hα0 : 0 < α := Real.sqrt_pos.mpr hpos
  have hα2 : α ^ 2 = -K * ‖v‖ ^ 2 := Real.sq_sqrt hpos.le
  set θ := Real.arctan α with hθ
  have hs : √(1 - K * ‖v‖ ^ 2) = √(1 + α ^ 2) := by rw [hα2]; ring_nf
  have hS : 0 < √(1 - K * ‖v‖ ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hcos : Real.cos θ = 1 / √(1 - K * ‖v‖ ^ 2) := by rw [hθ, Real.cos_arctan, hs]
  have hsin : Real.sin θ = α / √(1 - K * ‖v‖ ^ 2) := by rw [hθ, Real.sin_arctan, hs]
  have key : ∀ m : ℕ, ∃ r : ℝ, r • v ∈ D ∧
      Λ (r • v) (1, 0) = (Real.cos (m * θ), (-(Real.sin (m * θ) / α)) • v) := by
    intro m
    induction m with
    | zero => exact ⟨0, by simpa using hF.zero_mem, by simp [hF.map_zero]⟩
    | succ m ih =>
      obtain ⟨r, hr, hP⟩ := ih
      obtain ⟨w, hw, hcomp⟩ := hF.closed v hv r hr
      have hstep : Λ v (Λ (r • v) (1, 0)) =
          (Real.cos ((m + 1 : ℕ) * θ), (-(Real.sin ((m + 1 : ℕ) * θ) / α)) • v) := by
        rw [hP, hK v hv, boost_line K hv0]
        push_cast
        rw [add_mul, one_mul, Real.cos_add, Real.sin_add, hcos, hsin]
        refine Prod.ext ?_ ?_
        · dsimp only
          field_simp
          linear_combination Real.sin (m * θ) * hα2
        · dsimp only
          congr 1
          field_simp
          ring
      have hwP : Λ w (1, 0) =
          (Real.cos ((m + 1 : ℕ) * θ), (-(Real.sin ((m + 1 : ℕ) * θ) / α)) • v) := by
        rw [← hcomp, hstep]
      have hwP' := hwP
      have hw1 : 0 < 1 - K * ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
      set γ := 1 / √(1 - K * ‖w‖ ^ 2) with hγdef
      have hγ : 0 < γ := one_div_pos.mpr (Real.sqrt_pos.mpr hw1)
      rw [hK w hw, boost_one_zero] at hwP
      have h2 := congrArg Prod.snd hwP
      dsimp only at h2
      have hweq : w = (Real.sin ((m + 1 : ℕ) * θ) / α / γ) • v := by
        calc w = (-γ)⁻¹ • ((-γ) • w) := by
              rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hγ.ne'), one_smul]
          _ = _ := by
              rw [h2, smul_smul]
              congr 1
              field_simp
      exact ⟨_, hweq ▸ hw, hweq ▸ hwP'⟩
  have hθ0 : 0 < θ := Real.arctan_pos.mpr hα0
  have hθ1 : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two α
  obtain ⟨r, hr, hP⟩ := key ⌈Real.pi / 2 / θ⌉₊
  have h1 : Real.pi / 2 ≤ (⌈Real.pi / 2 / θ⌉₊ : ℝ) * θ := by
    have := Nat.le_ceil (Real.pi / 2 / θ)
    rwa [div_le_iff₀ hθ0] at this
  have h2 : (⌈Real.pi / 2 / θ⌉₊ : ℝ) * θ ≤ Real.pi + Real.pi / 2 := by
    have hm : (⌈Real.pi / 2 / θ⌉₊ : ℝ) < Real.pi / 2 / θ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have := mul_lt_mul_of_pos_right hm hθ0
    rw [add_mul, div_mul_cancel₀ _ hθ0.ne', one_mul] at this
    linarith [Real.pi_pos]
  have ho := hF.orthochronous _ hr
  rw [hP] at ho
  exact absurd ho (not_lt.mpr (Real.cos_nonpos_of_pi_div_two_le_of_le h1 h2))

/-- **Ignatowsky's theorem with the sign**: one constant `K ≥ 0` (Galileo for `K = 0`,
Lorentz with `c = 1/√K` for `K > 0`). -/
theorem ignatowsky_nonneg {D : Set E} {Λ : E → (ℝ × E) →ₗ[ℝ] (ℝ × E)} (hF : Family D Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ D, 0 < 1 - K * ‖v‖ ^ 2 ∧ ∀ p, Λ v p = boost K v p := by
  obtain ⟨K, hK⟩ := ignatowsky hF
  by_cases h : ∃ v ∈ D, v ≠ 0
  · obtain ⟨v, hv, hv0⟩ := h
    exact ⟨K, nonneg_of_boost hF (fun u hu => (hK u hu).2) hv hv0, hK⟩
  · push Not at h
    refine ⟨0, le_rfl, fun v hv => ?_⟩
    obtain rfl := h v hv
    refine ⟨by simp, fun p => ?_⟩
    rw [hF.map_zero, boost_zero]
    rfl

end IgnatowskyN1
