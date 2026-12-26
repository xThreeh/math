import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ignatowsky's theorem in dimension n+1

Spacetime is `ℝ × E`, time first, where `E` is any real inner product space (for `E = ℝⁿ` this is
`n+1` dimensions). A change of inertial frame moving with velocity `v ∈ D ⊆ E` is a linear map
`Λ v : ℝ × E → ℝ × E`. The hypotheses (`Family D Λ`) are:

* `Λ 0 = id` and `0 ∈ D`;
* the primed origin moves with velocity `v`: events `(t, t v)` have spatial part `0`;
* isotropy: `D` is invariant under every linear isometry `R` of `E`, and
  `Λ (R v) ∘ (id × R) = (id × R) ∘ Λ v`;
* reciprocity: `Λ v ∘ Λ (-v) = id`;
* closure for collinear velocities: if `v` and `r v` are admissible, `Λ v ∘ Λ (r v) = Λ w` for some
  admissible `w`. Closure is only asked for collinear velocities, because two boosts in different
  directions compose to a boost followed by a rotation (Wigner rotation);
* orthochronous: the time coefficient `(Λ v (1, 0)).1` is positive;
* transverse orientation: a direction `w` orthogonal to `v` is not reversed,
  `0 ≤ ⟪(Λ v (0, w)).2, w⟫`.

The last two hypotheses fix signs. Without them one can multiply the time axis, or the plane
orthogonal to `v`, by a sign that depends on `v` and keep all the other hypotheses.

**Result** (`ignatowsky`). There is one real constant `K` such that for every `v ∈ D`,
`1 - K ‖v‖² > 0` and `Λ v` is the boost

  `t' = γ (t - K ⟪v, x⟫)`,  `x' = x + ((γ - 1) ⟪v, x⟫ / ‖v‖² - γ t) v`,  `γ = 1 / √(1 - K ‖v‖²)`.

`K = 0` gives the Galilean transformations and `K = 1/c²` the Lorentz boosts. Linearity is
assumed, not derived.
-/

open scoped RealInnerProductSpace
open Submodule

namespace IgnatowskyN1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear isometry of space acting on spacetime, time untouched. -/
def act (R : E ≃ₗᵢ[ℝ] E) (p : ℝ × E) : ℝ × E := (p.1, R p.2)

@[simp] lemma act_fst (R : E ≃ₗᵢ[ℝ] E) (p : ℝ × E) : (act R p).1 = p.1 := rfl
@[simp] lemma act_snd (R : E ≃ₗᵢ[ℝ] E) (p : ℝ × E) : (act R p).2 = R p.2 := rfl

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

/-! ## Reflections -/

/-- Reflection in the hyperplane orthogonal to `w`. -/
noncomputable abbrev refl (w : E) : E ≃ₗᵢ[ℝ] E := (span ℝ {w})ᗮ.reflection

lemma refl_apply (w y : E) : refl w y = y - (2 * (⟪w, y⟫ / ‖w‖ ^ 2)) • w := by
  rw [reflection_orthogonal_apply, reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id]
  module

lemma refl_of_inner_eq_zero {w y : E} (h : ⟪w, y⟫ = 0) : refl w y = y := by
  simp [refl_apply, h]

lemma refl_self (w : E) : refl w w = -w :=
  reflection_orthogonalComplement_singleton_eq_neg w

lemma refl_refl (w y : E) : refl w (refl w y) = y := reflection_reflection _ y

lemma eq_smul_of_refl_eq_neg {w y : E} (h : refl w y = -y) :
    y = (⟪w, y⟫ / ‖w‖ ^ 2) • w := by
  rw [refl_apply] at h
  have h2 : (2 : ℝ) • y = (2 : ℝ) • ((⟪w, y⟫ / ‖w‖ ^ 2) • w) := by
    rw [smul_smul]; linear_combination (norm := module) h
  exact smul_right_injective E two_ne_zero h2

lemma inner_eq_zero_of_refl_eq {w y : E} (hw : w ≠ 0) (h : refl w y = y) : ⟪w, y⟫ = 0 := by
  rw [refl_apply, sub_eq_self, smul_eq_zero] at h
  have hn : ‖w‖ ^ 2 ≠ 0 := by positivity
  rcases h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · rwa [div_eq_zero_iff, or_iff_left hn] at h
  · exact absurd h hw

/-- A vector orthogonal to everything orthogonal to `v` is a multiple of `v`. -/
lemma eq_smul_of_perp {v y : E} (hv : v ≠ 0) (h : ∀ w, ⟪v, w⟫ = 0 → ⟪w, y⟫ = 0) :
    y = (⟪v, y⟫ / ‖v‖ ^ 2) • v := by
  set c := ⟪v, y⟫ / ‖v‖ ^ 2
  have hn : ‖v‖ ^ 2 ≠ 0 := by positivity
  have hz : ⟪v, y - c • v⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [c, div_mul_cancel₀ _ hn, sub_self]
  have h1 := h _ hz
  have h2 : ⟪y - c • v, y - c • v⟫ = 0 := by
    rw [inner_sub_right, h1, real_inner_smul_right, real_inner_comm, hz]; ring
  rw [inner_self_eq_zero, sub_eq_zero] at h2
  exact h2

/-! ## The boost along one velocity -/

section OneVelocity

variable {D : Set E} {Λ : E → (ℝ × E) →ₗ[ℝ] (ℝ × E)}

lemma map_smul' (L : (ℝ × E) →ₗ[ℝ] (ℝ × E)) (c : ℝ) (p : ℝ × E) : L (c • p) = c • L p :=
  L.map_smul c p

lemma isotropy_fix (hF : Family D Λ) {v w : E} (hv : v ∈ D) (hvw : ⟪v, w⟫ = 0) (p : ℝ × E) :
    Λ v (act (refl w) p) = act (refl w) (Λ v p) := by
  have h := hF.isotropy (refl w) v hv p
  rwa [refl_of_inner_eq_zero (by rwa [real_inner_comm])] at h

/-- `Λ (-v)` in terms of `Λ v`, through the reflection that sends `v` to `-v`. -/
lemma neg_apply (hF : Family D Λ) {v : E} (hv : v ∈ D) (q : ℝ × E) :
    Λ (-v) q = act (refl v) (Λ v (act (refl v) q)) := by
  have h := hF.isotropy (refl v) v hv (act (refl v) q)
  rw [refl_self] at h
  have hq : act (refl v) (act (refl v) q) = q := by simp [act]
  rwa [hq] at h

/-- Transverse directions are untouched. -/
lemma transverse_apply (hF : Family D Λ) {v w : E} (hv : v ∈ D) (hvw : ⟪v, w⟫ = 0) :
    Λ v (0, w) = (0, w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact (Λ v).map_zero
  -- the reflection in `w⊥` fixes `v` and reverses `w`
  have h := isotropy_fix hF hv hvw (0, w)
  have hneg : act (refl w) ((0 : ℝ), w) = -((0 : ℝ), w) := by simp [act, refl_self]
  rw [hneg, map_neg] at h
  set b := (Λ v (0, w)).1
  set y := (Λ v (0, w)).2
  have hb : b = 0 := by
    have := congrArg Prod.fst h; simp [act] at this; linarith
  have hy : refl w y = -y := by
    have := congrArg Prod.snd h; simp [act] at this; exact this.symm
  set c := ⟪w, y⟫ / ‖w‖ ^ 2
  have hyc : y = c • w := eq_smul_of_refl_eq_neg hy
  have hΛ : Λ v (0, w) = (0, c • w) := Prod.ext hb hyc
  -- `Λ (-v)` acts on `w` the same way
  have hm : Λ (-v) (0, w) = (0, c • w) := by
    rw [neg_apply hF hv]
    have : act (refl v) ((0 : ℝ), w) = (0, w) := by
      simp [act, refl_of_inner_eq_zero hvw]
    have hvcw : ⟪v, c • w⟫ = 0 := by rw [real_inner_smul_right, hvw, mul_zero]
    rw [this, hΛ]
    simp [act, refl_of_inner_eq_zero hvcw]
  -- reciprocity gives `c² = 1`
  have hr := hF.reciprocity v hv (0, w)
  have hcw : ((0 : ℝ), c • w) = c • ((0 : ℝ), w) := by simp
  rw [hm, hcw, map_smul, hΛ] at hr
  have hc2 : (c * c) • w = (1 : ℝ) • w := by
    have := congrArg Prod.snd hr; simp [smul_smul] at this; simpa using this
  have hc2' : c * c = 1 := smul_left_injective ℝ hw hc2
  -- the transverse orientation picks `c = 1`
  have ht := hF.transverse v hv w hvw
  rw [hΛ, real_inner_smul_left, real_inner_self_eq_norm_sq] at ht
  have hwpos : 0 < ‖w‖ ^ 2 := by positivity
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left ht hwpos
  have hc1 : c = 1 := by nlinarith
  rw [hΛ, hc1, one_smul]

/-- The coefficients of `Λ v` in the plane spanned by time and `v`. -/
noncomputable def coefA (Λ : E → (ℝ × E) →ₗ[ℝ] (ℝ × E)) (v : E) : ℝ := (Λ v (1, 0)).1
noncomputable def coefB (Λ : E → (ℝ × E) →ₗ[ℝ] (ℝ × E)) (v : E) : ℝ := (Λ v (0, v)).1
noncomputable def coefK (Λ : E → (ℝ × E) →ₗ[ℝ] (ℝ × E)) (v : E) : ℝ :=
  -coefB Λ v / (coefA Λ v * ‖v‖ ^ 2)

/-- The longitudinal block: `Λ v (1, 0) = (a, -a v)`, `Λ v (0, v) = (β, a v)`, `a² + a β = 1`. -/
lemma longitudinal (hF : Family D Λ) {v : E} (hv : v ∈ D) (hv0 : v ≠ 0) :
    Λ v (1, 0) = (coefA Λ v, (-coefA Λ v) • v) ∧
    Λ v (0, v) = (coefB Λ v, coefA Λ v • v) ∧
    coefA Λ v ^ 2 + coefA Λ v * coefB Λ v = 1 := by
  set a := coefA Λ v
  set β := coefB Λ v
  set y := (Λ v (0, v)).2
  -- `y` is a multiple of `v`
  have hy : y = (⟪v, y⟫ / ‖v‖ ^ 2) • v := by
    refine eq_smul_of_perp hv0 fun w hvw => ?_
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have h := isotropy_fix hF hv hvw (0, v)
    have hfix : act (refl w) ((0 : ℝ), v) = (0, v) := by
      simp [act, refl_of_inner_eq_zero (by rwa [real_inner_comm] : ⟪w, v⟫ = 0)]
    rw [hfix] at h
    have := congrArg Prod.snd h
    simp only [act_snd] at this
    exact inner_eq_zero_of_refl_eq hw this.symm
  set μ := ⟪v, y⟫ / ‖v‖ ^ 2
  have hB : Λ v (0, v) = (β, μ • v) := Prod.ext rfl hy
  -- the origin condition gives the spatial part of `Λ v (1, 0)`
  have hA : Λ v (1, 0) = (a, (-μ) • v) := by
    refine Prod.ext rfl ?_
    have h0 := hF.origin v hv 1
    have hsplit : ((1 : ℝ), (1 : ℝ) • v) = (1, 0) + (0, v) := by simp
    rw [hsplit, map_add, Prod.snd_add, hB] at h0
    simp only at h0
    rw [neg_smul, eq_neg_iff_add_eq_zero, h0]
  -- `Λ (-v)` on the same two vectors
  have hmA : Λ (-v) (1, 0) = (a, μ • v) := by
    rw [neg_apply hF hv]
    have : act (refl v) ((1 : ℝ), (0 : E)) = (1, 0) := by simp [act]
    rw [this, hA]; simp [act, refl_self]
  have hmB : Λ (-v) (0, v) = (-β, μ • v) := by
    rw [neg_apply hF hv]
    have : act (refl v) ((0 : ℝ), v) = -((0 : ℝ), v) := by simp [act, refl_self]
    rw [this, map_neg, hB]; simp [act, refl_self]
  -- reciprocity on both vectors
  have hsplitA : (a, μ • v) = a • ((1 : ℝ), (0 : E)) + μ • ((0 : ℝ), v) := by simp
  have hsplitB : (-β, μ • v) = (-β) • ((1 : ℝ), (0 : E)) + μ • ((0 : ℝ), v) := by simp
  have r1 := hF.reciprocity v hv (1, 0)
  rw [hmA, hsplitA, map_add, map_smul, map_smul, hA, hB] at r1
  have r2 := hF.reciprocity v hv (0, v)
  rw [hmB, hsplitB, map_add, map_smul, map_smul, hA, hB] at r2
  have r1t : a * a + μ * β = 1 := by
    have := congrArg Prod.fst r1; simpa using this
  have r2s : (-β * -μ + μ * μ) • v = (1 : ℝ) • v := by
    have := congrArg Prod.snd r2
    simp only [Prod.snd_add, Prod.smul_snd, smul_smul] at this
    rw [← add_smul] at this; simpa using this
  have r2s' : β * μ + μ * μ = 1 := by
    have := smul_left_injective ℝ hv0 r2s; linarith
  have r1s : (a * -μ + μ * μ) • v = (0 : ℝ) • v := by
    have := congrArg Prod.snd r1
    simp only [Prod.snd_add, Prod.smul_snd, smul_smul] at this
    rw [← add_smul] at this; simpa using this
  have r1s' : μ * (μ - a) = 0 := by
    have := smul_left_injective ℝ hv0 r1s; linarith
  have hμ : μ ≠ 0 := by rintro h; rw [h] at r2s'; simp at r2s'
  have hμa : μ = a := by
    rcases mul_eq_zero.mp r1s' with h | h
    · exact absurd h hμ
    · linarith
  refine ⟨by rw [hA, hμa], by rw [hB, hμa], ?_⟩
  rw [hμa] at r1t; linarith

/-- For one admissible velocity, `Λ v` is the boost with constant `coefK Λ v`. -/
lemma boost_of_mem (hF : Family D Λ) {v : E} (hv : v ∈ D) (hv0 : v ≠ 0) :
    0 < 1 - coefK Λ v * ‖v‖ ^ 2 ∧ 1 / Real.sqrt (1 - coefK Λ v * ‖v‖ ^ 2) = coefA Λ v ∧
      ∀ p, Λ v p = boost (coefK Λ v) v p := by
  obtain ⟨hA, hB, hab⟩ := longitudinal hF hv hv0
  set a := coefA Λ v
  set β := coefB Λ v
  have ha : 0 < a := hF.orthochronous v hv
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  have hK : coefK Λ v * ‖v‖ ^ 2 = -β / a := by
    change -β / (a * ‖v‖ ^ 2) * ‖v‖ ^ 2 = -β / a
    field_simp
  have hpos : 1 - coefK Λ v * ‖v‖ ^ 2 = 1 / a ^ 2 := by
    rw [hK]; field_simp; linarith
  have hγ : 1 / Real.sqrt (1 - coefK Λ v * ‖v‖ ^ 2) = a := by
    rw [hpos, Real.sqrt_div' 1 (sq_nonneg a), Real.sqrt_one, Real.sqrt_sq ha.le]; simp
  refine ⟨by rw [hpos]; positivity, hγ, fun p => ?_⟩
  obtain ⟨t, x⟩ := p
  set s := ⟪v, x⟫ / ‖v‖ ^ 2
  set z := x - s • v
  have hz : ⟪v, z⟫ = 0 := by
    simp only [z, s, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp; ring
  have hsplit : (t, x) = t • ((1 : ℝ), (0 : E)) + s • ((0 : ℝ), v) + ((0 : ℝ), z) := by
    simp [z]
  rw [hsplit, map_add, map_add, map_smul, map_smul, hA, hB, transverse_apply hF hv hz]
  simp only [boost, hγ]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_zero, mul_one, mul_zero,
      Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
    rw [inner_add_right, hz, show ⟪v, s • v⟫ = s * ‖v‖ ^ 2 by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq], add_zero]
    have hKa : a * coefK Λ v * ‖v‖ ^ 2 = -β := by
      rw [mul_assoc, hK]; field_simp
    linear_combination s * hKa
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, add_zero, smul_smul]
    rw [inner_add_right, hz, show ⟪v, s • v⟫ = s * ‖v‖ ^ 2 by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq], add_zero]
    have : (a - 1) / ‖v‖ ^ 2 * (s * ‖v‖ ^ 2) = (a - 1) * s := by field_simp
    rw [this]
    module

end OneVelocity

/-! ## One constant for all velocities -/

section Universal

variable {D : Set E} {Λ : E → (ℝ × E) →ₗ[ℝ] (ℝ × E)}

lemma coefK_iso (hF : Family D Λ) (R : E ≃ₗᵢ[ℝ] E) {v : E} (hv : v ∈ D) :
    coefK Λ (R v) = coefK Λ v := by
  have hA : coefA Λ (R v) = coefA Λ v := by
    have h := hF.isotropy R v hv (1, 0)
    simp only [act, map_zero] at h
    simp only [coefA, h]
  have hB : coefB Λ (R v) = coefB Λ v := by
    have h := hF.isotropy R v hv (0, v)
    simp only [act] at h
    simp only [coefB, h]
  simp only [coefK, hA, hB, LinearIsometryEquiv.norm_map]

lemma coefK_collinear (hF : Family D Λ) {v : E} (hv : v ∈ D) (hv0 : v ≠ 0) {r : ℝ}
    (hr : r ≠ 0) (hrv : r • v ∈ D) : coefK Λ (r • v) = coefK Λ v := by
  have hrv0 : r • v ≠ 0 := smul_ne_zero hr hv0
  obtain ⟨hA1, hB1, -⟩ := longitudinal hF hv hv0
  obtain ⟨hA2, hB2, -⟩ := longitudinal hF hrv hrv0
  set a1 := coefA Λ v
  set b1 := coefB Λ v
  set a2 := coefA Λ (r • v)
  set b2 := coefB Λ (r • v)
  have ha1 : 0 < a1 := hF.orthochronous v hv
  have ha2 : 0 < a2 := hF.orthochronous _ hrv
  obtain ⟨w, hw, hcomp⟩ := hF.closed v hv r hrv
  -- `Λ (r v)` on `(0, v)`
  have hB2' : Λ (r • v) (0, v) = (b2 / r, a2 • v) := by
    have : ((0 : ℝ), v) = r⁻¹ • ((0 : ℝ), r • v) := by simp [smul_smul, hr]
    rw [this, map_smul, hB2]
    refine Prod.ext (by simp [div_eq_inv_mul]) ?_
    simp [smul_smul]; congr 1; field_simp
  -- the composite on `(1, 0)` and `(0, v)`
  have c1 : Λ w (1, 0) = (a1 * a2 - b1 * a2 * r, (-(a1 * a2 * (1 + r))) • v) := by
    rw [← hcomp, hA2]
    have : (a2, (-a2) • r • v) = a2 • ((1 : ℝ), (0 : E)) + (-a2 * r) • ((0 : ℝ), v) := by
      simp [smul_smul]
    rw [this, map_add, map_smul, map_smul, hA1, hB1]
    refine Prod.ext (by simp; ring) ?_
    simp only [Prod.snd_add, Prod.smul_snd, smul_smul, ← add_smul]; congr 1; ring
  have c2 : (Λ w (0, v)).2 = (a1 * a2 - a1 * b2 / r) • v := by
    rw [← hcomp, hB2']
    have : (b2 / r, a2 • v) = (b2 / r) • ((1 : ℝ), (0 : E)) + a2 • ((0 : ℝ), v) := by simp
    rw [this, map_add, map_smul, map_smul, hA1, hB1]
    simp only [Prod.snd_add, Prod.smul_snd, smul_smul, ← add_smul]; congr 1; ring
  -- the spatial part of `Λ w (0, v)` along `v` is the time coefficient of `Λ w`
  have key : a1 * a2 - a1 * b2 / r = a1 * a2 - b1 * a2 * r := by
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [hF.map_zero] at c1 c2
      have e1 := congrArg Prod.fst c1
      simp only [LinearMap.id_apply] at e1 c2
      have e2 : (1 : ℝ) • v = (a1 * a2 - a1 * b2 / r) • v := by rw [one_smul]; exact c2
      have := smul_left_injective ℝ hv0 e2
      linarith
    · obtain ⟨hAw, hBw, -⟩ := longitudinal hF hw hw0
      set aw := coefA Λ w
      have haw : 0 < aw := hF.orthochronous w hw
      rw [hAw] at c1
      have e1 := congrArg Prod.fst c1
      have e2 := congrArg Prod.snd c1
      simp only at e1 e2
      -- `w = λ v`
      set c := a1 * a2 * (1 + r)
      have hwv : w = (c / aw) • v := by
        have : aw • w = c • v := by
          have := congrArg Neg.neg e2; simpa [neg_smul] using this
        rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ haw.ne', one_smul]
      have hc : c ≠ 0 := by
        rintro hc; rw [hc, zero_div, zero_smul] at hwv; exact hw0 hwv
      have hvw : v = (aw / c) • w := by
        rw [hwv, smul_smul, div_mul_div_cancel₀ hc, div_self haw.ne', one_smul]
      have : (Λ w (0, v)).2 = aw • v := by
        have h0 : ((0 : ℝ), v) = (aw / c) • ((0 : ℝ), w) := by
          conv_lhs => rw [hvw]
          simp
        rw [h0, map_smul, hBw]
        simp only [Prod.smul_snd, smul_smul]
        conv_rhs => rw [hvw, smul_smul]
        ring_nf
      rw [this] at c2
      have := smul_left_injective ℝ hv0 c2
      linarith
  have hb : a1 * b2 = b1 * a2 * r ^ 2 := by
    have k2 : a1 * b2 / r = b1 * a2 * r := by linarith
    have := (div_eq_iff hr).mp k2
    linear_combination this
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  change -b2 / (a2 * ‖r • v‖ ^ 2) = -b1 / (a1 * ‖v‖ ^ 2)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hr2 : 0 < r ^ 2 := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-‖v‖ ^ 2) * hb

lemma coefK_const (hF : Family D Λ) {v v' : E} (hv : v ∈ D) (hv0 : v ≠ 0) (hv' : v' ∈ D)
    (hv'0 : v' ≠ 0) : coefK Λ v' = coefK Λ v := by
  -- `u` has the length of `v` and the direction of `v'`
  set r := ‖v‖ / ‖v'‖
  have hr : r ≠ 0 := div_ne_zero (norm_ne_zero_iff.mpr hv0) (norm_ne_zero_iff.mpr hv'0)
  set u := r • v'
  have hnu : ‖u‖ = ‖v‖ := by
    simp only [u, r, norm_smul, Real.norm_eq_abs, abs_div, abs_norm]
    field_simp
  -- an isometry sends `v` to `u`
  obtain ⟨R, hR⟩ : ∃ R : E ≃ₗᵢ[ℝ] E, R v = u := by
    rcases eq_or_ne v u with h | h
    · exact ⟨LinearIsometryEquiv.refl ℝ E, by simp [h]⟩
    refine ⟨refl (v - u), ?_⟩
    have hd : ‖v - u‖ ^ 2 = 2 * ⟪v - u, v⟫ := by
      rw [norm_sub_sq_real, hnu, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm u v]
      ring
    have hne : ‖v - u‖ ^ 2 ≠ 0 := by
      have : v - u ≠ 0 := sub_ne_zero.mpr h
      positivity
    rw [refl_apply]
    have hx : ⟪v - u, v⟫ ≠ 0 := by
      intro h0; apply hne; rw [hd, h0, mul_zero]
    have : 2 * (⟪v - u, v⟫ / ‖v - u‖ ^ 2) = 1 := by
      rw [hd, mul_div_assoc', mul_div_mul_left _ _ two_ne_zero, div_self hx]
    rw [this, one_smul]; abel
  have huD : u ∈ D := hR ▸ hF.iso_mem R v hv
  have h1 : coefK Λ u = coefK Λ v := hR ▸ coefK_iso hF R hv
  have hu0 : u ≠ 0 := smul_ne_zero hr hv'0
  have hv'u : v' = r⁻¹ • u := by simp [u, smul_smul, hr]
  have h2 : coefK Λ v' = coefK Λ u := by
    rw [hv'u]; exact coefK_collinear hF huD hu0 (inv_ne_zero hr) (hv'u ▸ hv')
  rw [h2, h1]

end Universal

/-- **Ignatowsky's theorem in dimension n+1.** -/
theorem ignatowsky {D : Set E} {Λ : E → (ℝ × E) →ₗ[ℝ] (ℝ × E)} (hF : Family D Λ) :
    ∃ K : ℝ, ∀ v ∈ D, 0 < 1 - K * ‖v‖ ^ 2 ∧ ∀ p, Λ v p = boost K v p := by
  by_cases h : ∃ v₀ ∈ D, v₀ ≠ 0
  · obtain ⟨v₀, hv₀, hv₀0⟩ := h
    refine ⟨coefK Λ v₀, fun v hv => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · refine ⟨by simp, fun p => ?_⟩
      rw [hF.map_zero]; simp [boost]
    · rw [← coefK_const hF hv₀ hv₀0 hv hv0]
      exact ⟨(boost_of_mem hF hv hv0).1, (boost_of_mem hF hv hv0).2.2⟩
  · push Not at h
    refine ⟨0, fun v hv => ?_⟩
    rw [h v hv, hF.map_zero]
    exact ⟨by simp, fun p => by simp [boost]⟩

/-! ## What the boost is, and a family that satisfies the hypotheses -/

/-- At zero velocity the boost is the identity (the junk value `x / 0 = 0` does no harm here). -/
@[simp] lemma boost_zero (K : ℝ) (p : ℝ × E) : boost K (0 : E) p = p := by simp [boost]

/-- The boost keeps the quadratic form `t² - K ‖x‖²` (time, then space). -/
theorem boost_quadratic {K : ℝ} {v : E} (hK : 0 < 1 - K * ‖v‖ ^ 2) (p : ℝ × E) :
    (boost K v p).1 ^ 2 - K * ‖(boost K v p).2‖ ^ 2 = p.1 ^ 2 - K * ‖p.2‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  obtain ⟨t, x⟩ := p
  set g := 1 / Real.sqrt (1 - K * ‖v‖ ^ 2) with hg
  have hg2 : g ^ 2 * (1 - K * ‖v‖ ^ 2) = 1 := by
    rw [hg, div_pow, Real.sq_sqrt hK.le]; field_simp
  have hn : ‖v‖ ^ 2 ≠ 0 := by positivity
  simp only [boost, ← hg]
  set u := ⟪v, x⟫
  set c := (g - 1) / ‖v‖ ^ 2 * u - g * t
  have hc : c * ‖v‖ ^ 2 = (g - 1) * u - g * t * ‖v‖ ^ 2 := by
    simp only [c]; field_simp
  rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, real_inner_comm v x]
  simp only [mul_pow, sq_abs]
  apply mul_left_cancel₀ hn
  linear_combination (‖v‖ ^ 2 * t ^ 2 - K * u ^ 2) * hg2
    + K * (-c * ‖v‖ ^ 2 + g * ‖v‖ ^ 2 * t - g * u - u) * hc

/-- The Galilean transformations `(t, x) ↦ (t, x - t v)`. -/
def galilei (v : E) : (ℝ × E) →ₗ[ℝ] (ℝ × E) where
  toFun p := (p.1, p.2 - p.1 • v)
  map_add' p q := by ext <;> simp [add_smul]; abel
  map_smul' c p := by ext <;> simp [smul_sub, smul_smul]

/-- The hypotheses are not contradictory: the Galilean family on all velocities satisfies them. -/
theorem galilei_family : Family (Set.univ : Set E) galilei where
  zero_mem := trivial
  map_zero := by ext <;> simp [galilei]
  origin v _ t := by simp [galilei]
  iso_mem _ _ _ := trivial
  isotropy R v _ p := by ext <;> simp [galilei, act, map_sub, map_smul]
  reciprocity v _ p := by ext <;> simp [galilei]
  closed v _ r _ := ⟨(1 + r) • v, trivial, fun p => by
    ext <;> simp [galilei, add_smul, smul_smul]; abel⟩
  orthochronous v _ := by simp [galilei]
  transverse v _ w _ := by simp [galilei]

end IgnatowskyN1
