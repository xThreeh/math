import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The critical curve in the strip

For `|w| = 1` the equation `β + k cos u / sin² u = w` has at most two solutions in the open strip
`|Re u| < π / 2`, namely `± U(θ)` with `w = exp (i θ)`, and `U` is differentiable.
-/

open Complex Set ComplexConjugate

namespace LensShearBound

/-- The open strip without the pole. -/
def Strip : Set ℂ := {u | |u.re| < Real.pi / 2 ∧ u ≠ 0}

/-- First derivative of `β u - k / sin u`. -/
noncomputable def g1 (k : ℝ) (β u : ℂ) : ℂ := β + k * cos u / sin u ^ 2

/-- Second derivative of `β u - k / sin u`. -/
noncomputable def g2 (k : ℝ) (u : ℂ) : ℂ := -k * (1 + cos u ^ 2) / sin u ^ 3

theorem cos_re_pos {u : ℂ} (hu : |u.re| < Real.pi / 2) : 0 < (cos u).re := by
  have h1 := Real.cos_pos_of_mem_Ioo (abs_lt.1 hu)
  have h2 := Real.cosh_pos u.im
  have : (cos u).re = Real.cos u.re * Real.cosh u.im := by
    rw [Complex.cos_eq u, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh, ← ofReal_mul,
      ← ofReal_mul, sub_re, ofReal_re, re_ofReal_mul]
    simp
  rw [this]; positivity

theorem sin_ne_zero_of_strip {u : ℂ} (hu : u ∈ Strip) : sin u ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.1 h
  have h1 : u.re = n * Real.pi := by rw [hn]; simp
  have h2 := abs_lt.1 hu.1
  have hpi := Real.pi_pos
  rw [h1] at h2
  have a1 : (n : ℝ) < 1 := by nlinarith
  have a2 : (-1 : ℝ) < n := by nlinarith
  have a3 : n = 0 := by
    have b1 : n < 1 := by exact_mod_cast a1
    have b2 : -1 < n := by exact_mod_cast a2
    omega
  exact hu.2 (by rw [hn, a3]; simp)

theorem strip_ext {u v : ℂ} (hu : |u.re| < Real.pi / 2) (hv : |v.re| < Real.pi / 2)
    (hs : sin u = sin v) (hc : cos u = cos v) : u = v := by
  have h : exp (u * I) = exp (v * I) := by rw [exp_mul_I, exp_mul_I, hs, hc]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : u.re = v.re + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have h2 := abs_lt.1 hu
  have h3 := abs_lt.1 hv
  have hpi := Real.pi_pos
  have a1 : (n : ℝ) < 1 := by nlinarith
  have a2 : (-1 : ℝ) < n := by nlinarith
  have a3 : n = 0 := by
    have b1 : n < 1 := by exact_mod_cast a1
    have b2 : -1 < n := by exact_mod_cast a2
    omega
  rw [a3] at hn
  have : u * I = v * I := by simpa using hn
  exact mul_right_cancel₀ I_ne_zero this

theorem hasDerivAt_g1 (k : ℝ) (β : ℂ) {u : ℂ} (hu : sin u ≠ 0) :
    HasDerivAt (g1 k β) (g2 k u) u := by
  have h := (((hasDerivAt_cos u).const_mul (k : ℂ)).div ((hasDerivAt_sin u).pow 2)
    (pow_ne_zero 2 hu)).const_add β
  refine h.congr_deriv ?_
  unfold g2
  have : cos u ^ 2 = 1 - sin u ^ 2 := by linear_combination sin_sq_add_cos_sq u
  simp only [Pi.pow_apply]
  rw [this]
  field_simp
  push_cast
  linear_combination (-2 * (k : ℂ) * sin u) * this

/-! ### A square root -/

/-- Square root on the slit plane. -/
noncomputable def rt (z : ℂ) : ℂ := exp (log z / 2)

theorem rt_sq {z : ℂ} (hz : z ≠ 0) : rt z ^ 2 = z := by
  rw [rt, ← exp_natCast_mul]
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero, exp_log hz]

theorem rt_ne_zero (z : ℂ) : rt z ≠ 0 := exp_ne_zero _

theorem rt_re_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < (rt z).re := by
  rw [rt, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h : (log z / 2).im = arg z / 2 := by
    rw [show log z / 2 = ((1 / 2 : ℝ) : ℂ) * log z by push_cast; ring, im_ofReal_mul, log_im]; ring
  rw [h]
  have h1 := neg_pi_lt_arg z
  have h2 := (arg_le_pi z).lt_of_ne (mem_slitPlane_iff_arg.1 hz).1
  constructor <;> linarith

theorem differentiableAt_rt {z : ℂ} (hz : z ∈ slitPlane) : DifferentiableAt ℂ rt z :=
  ((differentiableAt_log hz).div_const 2).cexp

theorem differentiableAt_rt_comp {f : ℝ → ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (h : f t ∈ slitPlane) : DifferentiableAt ℝ (fun x => rt (f x)) t :=
  ((differentiableAt_rt h).restrictScalars ℝ).comp t hf

theorem re_pos_of_add_inv {z : ℂ} (h : 0 < (z + z⁻¹).re) : 0 < z.re := by
  rw [add_re, inv_re] at h
  by_contra h1
  have h2 : z.re / normSq z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h1) (normSq_nonneg z)
  linarith [not_lt.1 h1]

/-! ### The branch -/

section
variable (k : ℝ) (β : ℂ)

/-- `k / (2 (w - β))`. -/
noncomputable def tau (θ : ℝ) : ℂ := k / (2 * (exp (θ * I) - β))

/-- Angles at which the branch is smooth. -/
def Good (θ : ℝ) : Prop := 1 + tau k β θ ^ 2 ∈ slitPlane

/-- The cosine of the branch. -/
noncomputable def bc (θ : ℝ) : ℂ := -tau k β θ + rt (1 + tau k β θ ^ 2)

/-- The sine of the branch. -/
noncomputable def bs (θ : ℝ) : ℂ :=
  rt k * rt (bc k β θ) / (exp (θ / 2 * I) * rt (1 - β * exp (-(θ * I))))

/-- The branch. -/
noncomputable def bu (θ : ℝ) : ℂ := -I * log (bc k β θ + I * bs k β θ)

variable {k β}

theorem w_sub_ne (hβ : ‖β‖ < 1) (θ : ℝ) : exp (θ * I) - β ≠ 0 := by
  intro h
  have := norm_exp_ofReal_mul_I θ
  rw [sub_eq_zero.1 h] at this
  linarith

theorem one_sub_mem (hβ : ‖β‖ < 1) (θ : ℝ) : 1 - β * exp (-(θ * I)) ∈ slitPlane := by
  left
  have h1 : ‖β * exp (-(θ * I))‖ < 1 := by
    rw [norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one]
    exact hβ
  have := (re_le_norm (β * exp (-(θ * I)))).trans_lt h1
  rw [sub_re, one_re]; linarith

theorem bc_quad {θ : ℝ} (h : Good k β θ) :
    bc k β θ ^ 2 + 2 * tau k β θ * bc k β θ = 1 := by
  have := rt_sq (slitPlane_ne_zero h)
  unfold bc; linear_combination this

theorem bc_ne_zero {θ : ℝ} (h : Good k β θ) : bc k β θ ≠ 0 := by
  intro h0
  have := bc_quad h
  rw [h0] at this; simp at this

theorem bc_inv {θ : ℝ} (h : Good k β θ) :
    bc k β θ + (bc k β θ)⁻¹ = 2 * rt (1 + tau k β θ ^ 2) := by
  have h0 := bc_ne_zero h
  have h1 := bc_quad h
  have h2 : rt (1 + tau k β θ ^ 2) = bc k β θ + tau k β θ := by unfold bc; ring
  rw [h2]; field_simp; linear_combination -h1

theorem bc_re_pos {θ : ℝ} (h : Good k β θ) : 0 < (bc k β θ).re := by
  apply re_pos_of_add_inv
  rw [bc_inv h]
  have := rt_re_pos h
  simpa using this

theorem bs_sq (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) :
    (exp (θ * I) - β) * bs k β θ ^ 2 = k * bc k β θ := by
  have h1 : exp (θ / 2 * I) ^ 2 = exp (θ * I) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have h2 := rt_sq (slitPlane_ne_zero (one_sub_mem hβ θ))
  have h3 : exp (θ * I) * (1 - β * exp (-(θ * I))) = exp (θ * I) - β := by
    rw [mul_sub, mul_one, mul_left_comm, ← exp_add]; simp
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold bs
  rw [div_pow, mul_pow, mul_pow, h1, h2, rt_sq hk', rt_sq (bc_ne_zero h), h3]
  field_simp [w_sub_ne hβ θ]

theorem bs_ne_zero (θ : ℝ) : bs k β θ ≠ 0 :=
  div_ne_zero (mul_ne_zero (rt_ne_zero _) (rt_ne_zero _)) (mul_ne_zero (exp_ne_zero _) (rt_ne_zero _))

theorem bs_bc (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) :
    bs k β θ ^ 2 + bc k β θ ^ 2 = 1 := by
  have h1 := bs_sq hk hβ h
  have h2 := bc_quad h
  have h3 := w_sub_ne hβ θ
  have h4 : bs k β θ ^ 2 = 2 * tau k β θ * bc k β θ := by
    apply mul_left_cancel₀ h3
    rw [h1]; unfold tau; field_simp
  linear_combination h4 + h2

theorem bE_mul (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) :
    (bc k β θ + I * bs k β θ) * (bc k β θ - I * bs k β θ) = 1 := by
  linear_combination bs_bc hk hβ h - bs k β θ ^ 2 * I_sq

theorem bE_inv (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) :
    (bc k β θ + I * bs k β θ)⁻¹ = bc k β θ - I * bs k β θ :=
  inv_eq_of_mul_eq_one_right (bE_mul hk hβ h)

theorem bE_re_pos (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) :
    0 < (bc k β θ + I * bs k β θ).re := by
  apply re_pos_of_add_inv
  rw [bE_inv hk hβ h]
  have := bc_re_pos h
  have h2 : bc k β θ + I * bs k β θ + (bc k β θ - I * bs k β θ) = bc k β θ + bc k β θ := by ring
  rw [h2, add_re]; linarith

theorem exp_bu (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) :
    exp (bu k β θ * I) = bc k β θ + I * bs k β θ := by
  have h0 : bc k β θ + I * bs k β θ ≠ 0 := left_ne_zero_of_mul_eq_one (bE_mul hk hβ h)
  have : bu k β θ * I = log (bc k β θ + I * bs k β θ) := by
    unfold bu; linear_combination (-log (bc k β θ + I * bs k β θ)) * I_sq
  rw [this, exp_log h0]

theorem cos_bu (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) :
    cos (bu k β θ) = bc k β θ := by
  rw [Complex.cos, neg_mul, exp_neg, exp_bu hk hβ h, bE_inv hk hβ h]; ring

theorem sin_bu (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) :
    sin (bu k β θ) = bs k β θ := by
  rw [Complex.sin, neg_mul, exp_neg, exp_bu hk hβ h, bE_inv hk hβ h]
  linear_combination (-bs k β θ) * I_sq

theorem bu_mem (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) : bu k β θ ∈ Strip := by
  constructor
  · have h1 : (bu k β θ).re = arg (bc k β θ + I * bs k β θ) := by
      unfold bu; rw [← log_im]; simp
    rw [h1, abs_arg_lt_pi_div_two_iff]
    exact Or.inl (bE_re_pos hk hβ h)
  · intro h0
    have := sin_bu hk hβ h
    rw [h0, sin_zero] at this
    exact bs_ne_zero θ this.symm

theorem g1_bu (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) :
    g1 k β (bu k β θ) = exp (θ * I) := by
  have h1 := bs_sq hk hβ h
  have h2 := bs_ne_zero (k := k) (β := β) θ
  rw [g1, cos_bu hk hβ h, sin_bu hk hβ h, ← h1]
  field_simp; ring

theorem g2_ne_zero (hk : 0 < k) {u : ℂ} (hu : u ∈ Strip) : g2 k u ≠ 0 := by
  have h1 := sin_ne_zero_of_strip hu
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  refine div_ne_zero (mul_ne_zero (neg_ne_zero.2 hk') fun h => ?_) (pow_ne_zero 3 h1)
  have h2 := cos_re_pos hu.1
  have h3 : (cos u - I) * (cos u + I) = 0 := by linear_combination h - I_sq
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rw [sub_eq_zero.1 h4] at h2; simp at h2
  · rw [eq_neg_of_add_eq_zero_left h4] at h2; simp at h2

theorem differentiableAt_tau (hβ : ‖β‖ < 1) (θ : ℝ) : DifferentiableAt ℝ (tau k β) θ := by
  have hE : DifferentiableAt ℝ (fun θ : ℝ => exp (θ * I)) θ := by fun_prop
  unfold tau
  exact DifferentiableAt.fun_div (by fun_prop) ((hE.sub_const β).const_mul 2)
    (mul_ne_zero two_ne_zero (w_sub_ne hβ θ))

theorem differentiableAt_bc (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) :
    DifferentiableAt ℝ (bc k β) θ := by
  have hτ := differentiableAt_tau (k := k) hβ θ
  have h1 : DifferentiableAt ℝ (fun t : ℝ => rt (1 + tau k β t ^ 2)) θ :=
    differentiableAt_rt_comp (f := fun t => 1 + tau k β t ^ 2) ((hτ.fun_pow 2).const_add 1) h
  unfold bc
  exact hτ.fun_neg.fun_add h1

theorem differentiableAt_bs (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) :
    DifferentiableAt ℝ (bs k β) θ := by
  have h1 : DifferentiableAt ℝ (fun t : ℝ => rt (bc k β t)) θ :=
    differentiableAt_rt_comp (differentiableAt_bc hβ h) (Or.inl (bc_re_pos h))
  have h2 : DifferentiableAt ℝ (fun t : ℝ => rt (1 - β * exp (-(t * I)))) θ :=
    differentiableAt_rt_comp (f := fun t : ℝ => 1 - β * exp (-(t * I))) (by fun_prop)
      (one_sub_mem hβ θ)
  have h3 : DifferentiableAt ℝ (fun t : ℝ => exp (t / 2 * I)) θ := by fun_prop
  unfold bs
  exact DifferentiableAt.fun_div (h1.const_mul (rt k)) (h3.fun_mul h2)
    (mul_ne_zero (exp_ne_zero _) (rt_ne_zero _))

theorem differentiableAt_bu (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) :
    DifferentiableAt ℝ (bu k β) θ := by
  have h1 : DifferentiableAt ℝ (fun t : ℝ => bc k β t + I * bs k β t) θ :=
    (differentiableAt_bc hβ h).fun_add ((differentiableAt_bs hβ h).const_mul I)
  have h2 : DifferentiableAt ℝ log (bc k β θ + I * bs k β θ) :=
    (differentiableAt_log (Or.inl (bE_re_pos hk hβ h))).restrictScalars ℝ
  have h3 : DifferentiableAt ℝ (fun t : ℝ => log (bc k β t + I * bs k β t)) θ :=
    DifferentiableAt.comp (g := log) θ h2 h1
  unfold bu
  exact h3.const_mul _

theorem hasDerivAt_bu (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ)
    (hev : ∀ᶠ t in nhds θ, Good k β t) :
    HasDerivAt (bu k β) (I * exp (θ * I) / g2 k (bu k β θ)) θ := by
  have hu := bu_mem hk hβ h
  have h1 := (differentiableAt_bu hk hβ h).hasDerivAt
  have h2 : HasDerivAt (fun t => g1 k β (bu k β t)) (g2 k (bu k β θ) * deriv (bu k β) θ) θ :=
    (hasDerivAt_g1 k β (sin_ne_zero_of_strip hu)).comp_of_eq θ h1 rfl
  have h3 : HasDerivAt (fun t : ℝ => exp (t * I)) (exp (θ * I) * (1 * I)) θ :=
    ((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp
  have h4 := h2.unique (h3.congr_of_eventuallyEq (hev.mono fun t ht => g1_bu hk hβ ht))
  refine h1.congr_deriv ?_
  rw [eq_div_iff (g2_ne_zero hk hu)]
  linear_combination h4

theorem eventually_good (hβ : ‖β‖ < 1) {θ : ℝ} (h : Good k β θ) :
    ∀ᶠ t in nhds θ, Good k β t := by
  have hE : ContinuousAt (fun θ : ℝ => exp (θ * I)) θ := by fun_prop
  have hτ : ContinuousAt (fun t => 1 + tau k β t ^ 2) θ := by
    unfold tau
    exact continuousAt_const.add ((continuousAt_const.div (continuousAt_const.mul
      (hE.sub continuousAt_const)) (mul_ne_zero two_ne_zero (w_sub_ne hβ θ))).pow 2)
  exact hτ.eventually (isOpen_slitPlane.mem_nhds h)

/-- The two solutions in the strip. -/
theorem eq_bu_or (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} {u : ℂ} (hu : u ∈ Strip)
    (h : g1 k β u = exp (θ * I)) : Good k β θ ∧ (u = bu k β θ ∨ u = -bu k β θ) := by
  have hs := sin_ne_zero_of_strip hu
  have hc := cos_re_pos hu.1
  have hc0 : cos u ≠ 0 := by rintro h0; rw [h0] at hc; simp at hc
  have hq := w_sub_ne hβ θ
  have h1 : (exp (θ * I) - β) * sin u ^ 2 = k * cos u := by
    rw [← h, g1]; field_simp; ring
  have h2 : cos u ^ 2 + 2 * tau k β θ * cos u = 1 := by
    unfold tau
    field_simp
    linear_combination (exp (θ * I) - β) * sin_sq_add_cos_sq u - h1
  have h3 : 1 + tau k β θ ^ 2 = (cos u + tau k β θ) ^ 2 := by linear_combination -h2
  have h4 : 0 < (cos u + tau k β θ).re := by
    have h5 : cos u + tau k β θ = (1 / 2 : ℝ) * (cos u + (cos u)⁻¹) := by
      push_cast; field_simp; linear_combination h2
    rw [h5, re_ofReal_mul, add_re, inv_re]
    have : 0 < (cos u).re / normSq (cos u) := div_pos hc (normSq_pos.2 hc0)
    linarith
  have hG : Good k β θ := by
    unfold Good; rw [h3, mem_slitPlane_iff]
    by_contra hn
    push Not at hn
    rw [pow_two, mul_re, mul_im] at hn
    have : (cos u + tau k β θ).im = 0 := by nlinarith
    rw [this] at hn; nlinarith
  refine ⟨hG, ?_⟩
  have h6 : cos u = bc k β θ := by
    have h7 := bc_quad hG
    have h8 : (cos u - bc k β θ) * (cos u + bc k β θ + 2 * tau k β θ) = 0 := by
      linear_combination h2 - h7
    rcases mul_eq_zero.1 h8 with h9 | h9
    · exact sub_eq_zero.1 h9
    · exfalso
      have h10 := rt_re_pos hG
      have h11 : cos u + tau k β θ = -rt (1 + tau k β θ ^ 2) := by
        unfold bc at h9; linear_combination h9
      rw [h11, neg_re] at h4; linarith
  have h7 : (sin u - bs k β θ) * (sin u + bs k β θ) = 0 := by
    linear_combination sin_sq_add_cos_sq u - bs_bc hk hβ hG - (cos u + bc k β θ) * h6
  have hb := (bu_mem hk hβ hG).1
  rcases mul_eq_zero.1 h7 with h8 | h8
  · left
    exact strip_ext hu.1 hb (by rw [sin_bu hk hβ hG]; exact sub_eq_zero.1 h8)
      (by rw [cos_bu hk hβ hG, h6])
  · right
    exact strip_ext hu.1 (by rwa [neg_re, abs_neg])
      (by rw [sin_neg, sin_bu hk hβ hG]; exact eq_neg_of_add_eq_zero_left h8)
      (by rw [cos_neg, cos_bu hk hβ hG, h6])

theorem re_of_not_good (hk : 0 < k) (hβ : ‖β‖ < 1) {θ : ℝ} (h : ¬ Good k β θ) :
    (exp (θ * I)).re = β.re := by
  have hq := w_sub_ne hβ θ
  unfold Good at h
  rw [mem_slitPlane_iff] at h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  simp only [pow_two, add_re, one_re, mul_re, add_im, one_im, mul_im] at h1 h2
  have h3 : (tau k β θ).re = 0 := by
    have : (tau k β θ).re * (tau k β θ).im = 0 := by linarith
    rcases mul_eq_zero.1 this with h4 | h4
    · exact h4
    · rw [h4] at h1; nlinarith
  have h4 : tau k β θ = ((k / 2 : ℝ) : ℂ) * (exp (θ * I) - β)⁻¹ := by
    unfold tau; push_cast; field_simp
  rw [h4, re_ofReal_mul, inv_re, sub_re] at h3
  have h5 := normSq_pos.2 hq
  have h6 : (exp (θ * I)).re - β.re = 0 := by
    rcases mul_eq_zero.1 h3 with h7 | h7
    · linarith
    · exact (div_eq_zero_iff.1 h7).resolve_right h5.ne'
  linarith

end

/-! ### The function whose level lines are followed -/

/-- `β u - k / sin u`. -/
noncomputable def gf (k : ℝ) (β u : ℂ) : ℂ := β * u - k / sin u

/-- `a (β u - k / sin u) - conj a u`. -/
noncomputable def Fl (k : ℝ) (β a u : ℂ) : ℂ := a * gf k β u - conj a * u

/-- Derivative of `Fl`. -/
noncomputable def Fl1 (k : ℝ) (β a u : ℂ) : ℂ := a * g1 k β u - conj a

theorem hasStrictDerivAt_gf (k : ℝ) (β : ℂ) {u : ℂ} (hu : sin u ≠ 0) :
    HasStrictDerivAt (gf k β) (g1 k β u) u := by
  have h := ((hasStrictDerivAt_id u).const_mul β).sub
    ((hasStrictDerivAt_const u (k : ℂ)).div (hasStrictDerivAt_sin u) hu)
  refine h.congr_deriv ?_
  unfold g1; field_simp; ring

theorem hasStrictDerivAt_Fl (k : ℝ) (β a : ℂ) {u : ℂ} (hu : sin u ≠ 0) :
    HasStrictDerivAt (Fl k β a) (Fl1 k β a u) u := by
  have h := ((hasStrictDerivAt_gf k β hu).const_mul a).sub
    ((hasStrictDerivAt_id u).const_mul (conj a))
  refine h.congr_deriv ?_
  unfold Fl1; ring

theorem Fl_neg (k : ℝ) (β a u : ℂ) : Fl k β a (-u) = -Fl k β a u := by
  unfold Fl gf; rw [sin_neg, div_neg]; ring

/-- `a (conj u + β u - k / sin u) = Fl u + 2 Re (conj a u)`. -/
theorem mul_G (k : ℝ) (β a u : ℂ) :
    a * (conj u + gf k β u) = Fl k β a u + ((2 * (conj a * u).re : ℝ) : ℂ) := by
  have h : ((2 * (conj a * u).re : ℝ) : ℂ) = conj a * u + conj (conj a * u) := (add_conj _).symm
  rw [h, map_mul, conj_conj]; unfold Fl; ring

theorem isOpen_strip : IsOpen Strip := by
  have h1 : IsOpen {u : ℂ | |u.re| < Real.pi / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h1.inter isOpen_ne

end LensShearBound
