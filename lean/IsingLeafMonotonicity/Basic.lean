import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import IsingLeafMonotonicity.Algebra

/-!
# Finite Ising Heat-Bath Glauber Dynamics & Conditional Orthonormal Leaf Deformation

We define the continuous-time heat-bath Glauber Dirichlet form on an arbitrary finite graph `V`
with symmetric ferromagnetic couplings `J`, arbitrary external field `h`, and a pendant leaf `v`
attached only to `u ≠ v` with `h v = 0`.

Using the conditional orthonormal `(a, b)` deformation `fTilde J₀ J₁ u v f`, we prove:
1. `expect_fTilde`: exact invariance of the Gibbs expectation in `J₁`.
2. `variance_fTilde`: exact invariance of the Gibbs variance in `J₁`.
3. `dirichletSite_leaf_fTilde`: exact invariance of the leaf Dirichlet term in `J₁`.
4. `dirichletSite_other_fTilde`: exact invariance of every non-hub, non-leaf Dirichlet term in `J₁`.
5. `exists_hasDerivAt_dirichletForm_fTilde_nonpos`: exact derivative of `dirichletForm` along
   `fTilde` at `J₀`, which is `≤ 0` whenever `0 ≤ J₀` and `Monotone f`.
-/

namespace IsingLeafMonotonicity

open scoped BigOperators

abbrev Config (V : Type*) := V → Bool

def spin (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma spin_true : spin true = 1 := rfl
@[simp] lemma spin_false : spin false = -1 := rfl
lemma spin_sq (b : Bool) : (spin b) ^ 2 = 1 := by cases b <;> norm_num [spin]
lemma spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> norm_num [spin]

def upd {V : Type*} [DecidableEq V] (σ : Config V) (x : V) (b : Bool) : Config V :=
  Function.update σ x b

def flip {V : Type*} [DecidableEq V] (σ : Config V) (x : V) : Config V :=
  upd σ x (!σ x)

@[simp] lemma upd_self {V : Type*} [DecidableEq V] (σ : Config V) (x : V) (b : Bool) :
    upd σ x b x = b := by simp [upd]

lemma upd_of_ne {V : Type*} [DecidableEq V] (σ : Config V) {x y : V} (h : y ≠ x) (b : Bool) :
    upd σ x b y = σ y := by simp [upd, h]

@[simp] lemma upd_upd {V : Type*} [DecidableEq V] (σ : Config V) (x : V) (b₁ b₂ : Bool) :
    upd (upd σ x b₁) x b₂ = upd σ x b₂ := by simp [upd]

lemma upd_comm {V : Type*} [DecidableEq V] (σ : Config V) {x y : V} (h : x ≠ y) (b₁ b₂ : Bool) :
    upd (upd σ x b₁) y b₂ = upd (upd σ y b₂) x b₁ := by
  ext z
  by_cases h1 : z = y
  · subst h1; simp [upd, h.symm]
  · by_cases h2 : z = x
    · subst h2; simp [upd, h]
    · simp [upd, h1, h2]

lemma upd_eq_self {V : Type*} [DecidableEq V] (σ : Config V) (x : V) :
    upd σ x (σ x) = σ := by simp [upd]

lemma flip_flip {V : Type*} [DecidableEq V] (σ : Config V) (x : V) :
    flip (flip σ x) x = σ := by
  unfold flip upd
  simp

lemma flip_upd {V : Type*} [DecidableEq V] (σ : Config V) (x : V) (b : Bool) :
    flip (upd σ x b) x = upd σ x (!b) := by
  unfold flip upd
  simp

lemma flip_upd_ne {V : Type*} [DecidableEq V] (σ : Config V) {x y : V} (h : x ≠ y) (b : Bool) :
    flip (upd σ x b) y = upd (flip σ y) x b := by
  unfold flip upd
  rw [Function.update_of_ne h.symm, Function.update_comm h]

lemma sum_flip_eq {V : Type*} [Fintype V] [DecidableEq V] (x : V) (F : Config V → ℝ) :
    ∑ σ : Config V, F (flip σ x) = ∑ σ : Config V, F σ := by
  let e : Config V ≃ Config V :=
    Function.Involutive.toPerm (fun σ => flip σ x) (fun σ => flip_flip σ x)
  exact Fintype.sum_equiv e (fun σ => F (flip σ x)) F (fun _ => rfl)

lemma sum_config_split_site {V : Type*} [Fintype V] [DecidableEq V] (x : V) (F : Config V → ℝ) :
    ∑ σ : Config V, F σ =
      (1 / 2 : ℝ) * ∑ σ : Config V, (F (upd σ x true) + F (upd σ x false)) := by
  have h1 : ∀ σ : Config V, F (upd σ x true) + F (upd σ x false) = F σ + F (flip σ x) := by
    intro σ
    cases h : σ x
    · have hfalse : upd σ x false = σ := by rw [← h]; exact upd_eq_self σ x
      have htrue : upd σ x true = flip σ x := by unfold flip; rw [h]; rfl
      rw [hfalse, htrue, add_comm]
    · have htrue : upd σ x true = σ := by rw [← h]; exact upd_eq_self σ x
      have hfalse : upd σ x false = flip σ x := by unfold flip; rw [h]; rfl
      rw [htrue, hfalse]
  simp_rw [h1, Finset.sum_add_distrib, sum_flip_eq]
  ring

section Model

variable {V : Type*} [DecidableEq V]

noncomputable def J_with (J : V → V → ℝ) (u v : V) (J₁ : ℝ) : V → V → ℝ :=
  fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then J₁ else J x y

lemma J_with_symm {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x) (u v : V) (J₁ : ℝ) (x y : V) :
    J_with J u v J₁ x y = J_with J u v J₁ y x := by
  unfold J_with
  by_cases h1 : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · have h2 : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by tauto
    rw [if_pos h1, if_pos h2]
  · have h2 : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by tauto
    rw [if_neg h1, if_neg h2, hsym]

lemma J_with_diag {J : V → V → ℝ} (hdiag : ∀ x, J x x = 0) {u v : V} (huv : u ≠ v) (J₁ : ℝ) (x : V) :
    J_with J u v J₁ x x = 0 := by
  unfold J_with
  have h : ¬ ((x = u ∧ x = v) ∨ (x = v ∧ x = u)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact huv rfl
  rw [if_neg h, hdiag]

variable [Fintype V]

noncomputable def hamiltonian (J : V → V → ℝ) (h : V → ℝ) (σ : Config V) : ℝ :=
  (∑ x : V, h x * spin (σ x)) +
    (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, J x y * spin (σ x) * spin (σ y)

noncomputable def localField (J : V → V → ℝ) (h : V → ℝ) (σ : Config V) (x : V) : ℝ :=
  h x + ∑ y : V, J x y * spin (σ y)

lemma localField_upd_self {J : V → V → ℝ} (hdiag : ∀ x, J x x = 0) (h : V → ℝ)
    (σ : Config V) (x : V) (b : Bool) :
    localField J h (upd σ x b) x = localField J h σ x := by
  unfold localField
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y = x
  · subst hy; simp [hdiag]
  · rw [upd_of_ne σ hy]

lemma hamiltonian_upd_diff {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x) (hdiag : ∀ x, J x x = 0)
    (h : V → ℝ) (σ : Config V) (x : V) :
    hamiltonian J h (upd σ x true) - hamiltonian J h (upd σ x false) =
      2 * localField J h σ x := by
  unfold hamiltonian localField
  have h1 : (∑ y : V, h y * spin (upd σ x true y)) - (∑ y : V, h y * spin (upd σ x false y)) =
      2 * h x := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single x]
    · simp only [upd_self, spin_true, spin_false]; ring
    · intro y _ hy; rw [upd_of_ne σ hy, upd_of_ne σ hy]; ring
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  have h2 :
      (∑ a : V, ∑ b : V, J a b * spin (upd σ x true a) * spin (upd σ x true b)) -
      (∑ a : V, ∑ b : V, J a b * spin (upd σ x false a) * spin (upd σ x false b)) =
      4 * ∑ y : V, J x y * spin (σ y) := by
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ a : V,
        (∑ b : V, J a b * spin (upd σ x true a) * spin (upd σ x true b)) -
        (∑ b : V, J a b * spin (upd σ x false a) * spin (upd σ x false b)) =
        if a = x then 2 * ∑ b : V, J x b * spin (σ b) else 2 * J a x * spin (σ a) := by
      intro a
      rw [← Finset.sum_sub_distrib]
      by_cases ha : a = x
      · subst ha
        rw [if_pos rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b = a
        · subst hb; simp [hdiag]
        · rw [upd_self, upd_self, upd_of_ne σ hb, upd_of_ne σ hb]
          simp only [spin_true, spin_false]; ring
      · rw [if_neg ha, Finset.sum_eq_single x]
        · rw [upd_of_ne σ ha, upd_of_ne σ ha, upd_self, upd_self]
          simp only [spin_true, spin_false]; ring
        · intro b _ hb
          rw [upd_of_ne σ ha, upd_of_ne σ ha, upd_of_ne σ hb, upd_of_ne σ hb]; ring
        · intro hx; exact (hx (Finset.mem_univ x)).elim
    simp_rw [hsplit]
    rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ x), Finset.sum_singleton]
    have hrest : ∑ a ∈ Finset.univ.filter (· ≠ x), 2 * J a x * spin (σ a) =
        2 * ∑ a : V, J x a * spin (σ a) := by
      rw [Finset.mul_sum]
      have hsub : ∑ a ∈ Finset.univ.filter (· ≠ x), 2 * J a x * spin (σ a) =
          ∑ a : V, 2 * J x a * spin (σ a) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ x)]
        have hzero : ∑ a ∈ Finset.univ.filter (fun a => ¬ a ≠ x), 2 * J x a * spin (σ a) = 0 := by
          apply Finset.sum_eq_zero
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
          subst ha; simp [hdiag]
        rw [hzero, add_zero]
        apply Finset.sum_congr rfl
        intro a _; rw [hsym a x]
      rw [hsub]
      apply Finset.sum_congr rfl
      intro a _; ring
    rw [hrest]; ring
  linarith

noncomputable def gibbsWeight (J : V → V → ℝ) (h : V → ℝ) (σ : Config V) : ℝ :=
  Real.exp (hamiltonian J h σ)

omit [DecidableEq V] in
lemma gibbsWeight_pos (J : V → V → ℝ) (h : V → ℝ) (σ : Config V) : 0 < gibbsWeight J h σ :=
  Real.exp_pos _

noncomputable def Z (J : V → V → ℝ) (h : V → ℝ) : ℝ :=
  ∑ σ : Config V, gibbsWeight J h σ

lemma Z_pos (J : V → V → ℝ) (h : V → ℝ) : 0 < Z J h := by
  unfold Z
  exact Finset.sum_pos (fun σ _ => gibbsWeight_pos J h σ) ⟨fun _ => false, Finset.mem_univ _⟩

noncomputable def gibbsProb (J : V → V → ℝ) (h : V → ℝ) (σ : Config V) : ℝ :=
  gibbsWeight J h σ / Z J h

lemma gibbsProb_pos (J : V → V → ℝ) (h : V → ℝ) (σ : Config V) : 0 < gibbsProb J h σ :=
  div_pos (gibbsWeight_pos J h σ) (Z_pos J h)

lemma sum_gibbsProb (J : V → V → ℝ) (h : V → ℝ) : ∑ σ : Config V, gibbsProb J h σ = 1 := by
  unfold gibbsProb
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (Z_pos J h).ne'

noncomputable def expect (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) : ℝ :=
  ∑ σ : Config V, gibbsProb J h σ * f σ

noncomputable def variance (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) : ℝ :=
  ∑ σ : Config V, gibbsProb J h σ * (f σ - expect J h f) ^ 2

lemma variance_eq_secondMoment_sub_sq (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) :
    variance J h f = expect J h (fun σ => (f σ) ^ 2) - (expect J h f) ^ 2 := by
  unfold variance expect
  have hexp : ∀ σ, gibbsProb J h σ * (f σ - ∑ τ, gibbsProb J h τ * f τ) ^ 2 =
      gibbsProb J h σ * (f σ) ^ 2 -
      2 * (∑ τ, gibbsProb J h τ * f τ) * (gibbsProb J h σ * f σ) +
      (∑ τ, gibbsProb J h τ * f τ) ^ 2 * gibbsProb J h σ := by
    intro σ; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_gibbsProb]
  ring

noncomputable def pPlus (t : ℝ) : ℝ := Real.exp t / (2 * Real.cosh t)
noncomputable def pMinus (t : ℝ) : ℝ := Real.exp (-t) / (2 * Real.cosh t)

lemma pPlus_add_pMinus (t : ℝ) : pPlus t + pMinus t = 1 := by
  unfold pPlus pMinus
  have h : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  rw [← add_div, Real.cosh_eq]
  field_simp

lemma pPlus_mul_pMinus (t : ℝ) : pPlus t * pMinus t = 1 / (4 * (Real.cosh t) ^ 2) := by
  unfold pPlus pMinus
  have h : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  rw [Real.exp_neg]
  field_simp
  ring

noncomputable def flipRate (J : V → V → ℝ) (h : V → ℝ) (x : V) (σ : Config V) : ℝ :=
  if σ x then pMinus (localField J h σ x) else pPlus (localField J h σ x)

noncomputable def dirichletSite (J : V → V → ℝ) (h : V → ℝ) (x : V) (f : Config V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : Config V, gibbsProb J h σ * flipRate J h x σ * (f σ - f (flip σ x)) ^ 2

noncomputable def dirichletForm (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) : ℝ :=
  ∑ x : V, dirichletSite J h x f

lemma gibbsProb_site_pair {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x) (hdiag : ∀ x, J x x = 0)
    (h : V → ℝ) (x : V) (σ : Config V) :
    gibbsProb J h (upd σ x true) * pMinus (localField J h σ x) +
    gibbsProb J h (upd σ x false) * pPlus (localField J h σ x) =
      (gibbsProb J h (upd σ x true) + gibbsProb J h (upd σ x false)) /
        (2 * (Real.cosh (localField J h σ x)) ^ 2) := by
  set t := localField J h σ x
  have hdiff : hamiltonian J h (upd σ x true) = hamiltonian J h (upd σ x false) + 2 * t := by
    linarith [hamiltonian_upd_diff hsym hdiag h σ x]
  unfold gibbsProb gibbsWeight pPlus pMinus
  rw [hdiff, Real.exp_add]
  have hZ : Z J h ≠ 0 := (Z_pos J h).ne'
  have het : 0 < Real.exp t := Real.exp_pos t
  have hex : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
  rw [hex, Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

lemma dirichletSite_split {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x) (hdiag : ∀ x, J x x = 0)
    (h : V → ℝ) (x : V) (f : Config V → ℝ) :
    dirichletSite J h x f =
      (1 / 4 : ℝ) * ∑ σ : Config V,
        (gibbsProb J h (upd σ x true) + gibbsProb J h (upd σ x false)) /
          (2 * (Real.cosh (localField J h σ x)) ^ 2) *
        (f (upd σ x true) - f (upd σ x false)) ^ 2 := by
  unfold dirichletSite
  rw [sum_config_split_site x]
  have hterm : ∀ σ : Config V,
      gibbsProb J h (upd σ x true) * flipRate J h x (upd σ x true) *
          (f (upd σ x true) - f (flip (upd σ x true) x)) ^ 2 +
      gibbsProb J h (upd σ x false) * flipRate J h x (upd σ x false) *
          (f (upd σ x false) - f (flip (upd σ x false) x)) ^ 2 =
      (gibbsProb J h (upd σ x true) + gibbsProb J h (upd σ x false)) /
          (2 * (Real.cosh (localField J h σ x)) ^ 2) *
        (f (upd σ x true) - f (upd σ x false)) ^ 2 := by
    intro σ
    simp only [flipRate, upd_self, ite_true, Bool.false_eq_true, ite_false, flip_upd,
               Bool.not_true, Bool.not_false, localField_upd_self hdiag]
    have hsq : (f (upd σ x false) - f (upd σ x true)) ^ 2 =
        (f (upd σ x true) - f (upd σ x false)) ^ 2 := by ring
    rw [hsq, ← gibbsProb_site_pair hsym hdiag h x σ]
    ring
  simp_rw [hterm]
  ring

/-- Conditional expectation of `f` given `σ_{-v}` at reference coupling `J₀`. -/
noncomputable def aCoef (J₀ : ℝ) (u v : V) (f : Config V → ℝ) (σ : Config V) : ℝ :=
  pPlus (J₀ * spin (σ u)) * f (upd σ v true) + pMinus (J₀ * spin (σ u)) * f (upd σ v false)

/-- Normalized discrete gradient of `f` at leaf `v` at reference coupling `J₀`. -/
noncomputable def bCoef (J₀ : ℝ) (v : V) (f : Config V → ℝ) (σ : Config V) : ℝ :=
  (f (upd σ v true) - f (upd σ v false)) / (2 * Real.cosh J₀)

/-- Conditional orthonormal deformation `fTilde J₀ J₁ u v f` keeping `(a, b)` fixed in `J₁`. -/
noncomputable def fTilde (J₀ J₁ : ℝ) (u v : V) (f : Config V → ℝ) (σ : Config V) : ℝ :=
  aCoef J₀ u v f σ + bCoef J₀ v f σ * (spin (σ v) * Real.cosh J₁ - spin (σ u) * Real.sinh J₁)

omit [Fintype V] in
lemma aCoef_upd_leaf (J₀ : ℝ) {u v : V} (huv : u ≠ v) (f : Config V → ℝ) (σ : Config V) (b : Bool) :
    aCoef J₀ u v f (upd σ v b) = aCoef J₀ u v f σ := by
  unfold aCoef
  rw [upd_of_ne σ huv, upd_upd, upd_upd]

omit [Fintype V] in
lemma bCoef_upd_leaf (J₀ : ℝ) (v : V) (f : Config V → ℝ) (σ : Config V) (b : Bool) :
    bCoef J₀ v f (upd σ v b) = bCoef J₀ v f σ := by
  unfold bCoef
  rw [upd_upd, upd_upd]

omit [Fintype V] in
lemma fTilde_self (J₀ : ℝ) (u v : V) (f : Config V → ℝ) (σ : Config V) :
    fTilde J₀ J₀ u v f σ = f σ := by
  unfold fTilde aCoef bCoef pPlus pMinus
  have he : 0 < Real.exp J₀ := Real.exp_pos J₀
  cases hu : σ u <;> cases hv : σ v
  · have h1 : upd σ v false = σ := by rw [← hv]; exact upd_eq_self σ v
    rw [h1, spin_false, mul_neg_one, Real.cosh_neg, neg_neg, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    field_simp; ring
  · have h1 : upd σ v true = σ := by rw [← hv]; exact upd_eq_self σ v
    rw [h1, spin_false, spin_true, mul_neg_one, Real.cosh_neg, neg_neg, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    field_simp; ring
  · have h1 : upd σ v false = σ := by rw [← hv]; exact upd_eq_self σ v
    rw [h1, spin_true, spin_false, mul_one, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    field_simp; ring
  · have h1 : upd σ v true = σ := by rw [← hv]; exact upd_eq_self σ v
    rw [h1, spin_true, mul_one, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    field_simp; ring

private lemma leaf_ortho_mean (J₁ : ℝ) (bu : Bool) (A B : ℝ) :
    (Real.exp (J₁ * spin bu * 1) / Real.cosh J₁) * (A + B * (Real.cosh J₁ - spin bu * Real.sinh J₁)) +
    (Real.exp (J₁ * spin bu * (-1)) / Real.cosh J₁) * (A + B * (-Real.cosh J₁ - spin bu * Real.sinh J₁)) =
      2 * A := by
  have he : 0 < Real.exp J₁ := Real.exp_pos J₁
  cases bu <;>
    simp only [spin_false, spin_true, mul_one, mul_neg_one, neg_neg, Real.cosh_eq, Real.sinh_eq, Real.exp_neg] <;>
    (field_simp; ring)

private lemma leaf_ortho_sq (J₁ : ℝ) (bu : Bool) (A B : ℝ) :
    (Real.exp (J₁ * spin bu * 1) / Real.cosh J₁) * (A + B * (Real.cosh J₁ - spin bu * Real.sinh J₁)) ^ 2 +
    (Real.exp (J₁ * spin bu * (-1)) / Real.cosh J₁) * (A + B * (-Real.cosh J₁ - spin bu * Real.sinh J₁)) ^ 2 =
      2 * (A ^ 2 + B ^ 2) := by
  have he : 0 < Real.exp J₁ := Real.exp_pos J₁
  cases bu <;>
    simp only [spin_false, spin_true, mul_one, mul_neg_one, neg_neg, Real.cosh_eq, Real.sinh_eq, Real.exp_neg] <;>
    (field_simp; ring)

section Leaf

variable (J : V → V → ℝ) (h : V → ℝ) (u v : V)
variable (hsym : ∀ x y, J x y = J y x) (hdiag : ∀ x, J x x = 0)
variable (huv : u ≠ v) (hleaf : ∀ w, w ≠ u → J v w = 0) (hhv : h v = 0)

include huv in
lemma hamiltonian_J_with (J₁ : ℝ) (σ : Config V) :
    hamiltonian (J_with J u v J₁) h σ =
      hamiltonian (J_with J u v 0) h σ + J₁ * spin (σ u) * spin (σ v) := by
  unfold hamiltonian
  suffices hdiff :
      (∑ x : V, ∑ y : V, J_with J u v J₁ x y * spin (σ x) * spin (σ y)) -
      (∑ x : V, ∑ y : V, J_with J u v 0 x y * spin (σ x) * spin (σ y)) =
      2 * (J₁ * spin (σ u) * spin (σ v)) by
    linarith
  rw [← Finset.sum_sub_distrib]
  have hrow : ∀ x : V,
      (∑ y : V, J_with J u v J₁ x y * spin (σ x) * spin (σ y)) -
      (∑ y : V, J_with J u v 0 x y * spin (σ x) * spin (σ y)) =
      if x = u then J₁ * spin (σ u) * spin (σ v)
      else if x = v then J₁ * spin (σ v) * spin (σ u) else 0 := by
    intro x
    rw [← Finset.sum_sub_distrib]
    by_cases hxu : x = u
    · subst hxu
      rw [if_pos rfl, Finset.sum_eq_single v]
      · simp [J_with]
      · intro y _ hyv
        have h1 : ¬ ((x = x ∧ y = v) ∨ (x = v ∧ y = x)) := by
          rintro (⟨_, rfl⟩ | ⟨hxv, _⟩)
          · exact hyv rfl
          · exact huv hxv
        unfold J_with
        rw [if_neg h1, if_neg h1]; ring
      · intro hv; exact (hv (Finset.mem_univ v)).elim
    · rw [if_neg hxu]
      by_cases hxv : x = v
      · subst hxv
        rw [if_pos rfl, Finset.sum_eq_single u]
        · simp [J_with]
        · intro y _ hyu
          have h1 : ¬ ((x = u ∧ y = x) ∨ (x = x ∧ y = u)) := by
            rintro (⟨hxu', _⟩ | ⟨_, rfl⟩)
            · exact hxu hxu'
            · exact hyu rfl
          unfold J_with
          rw [if_neg h1, if_neg h1]; ring
        · intro hu; exact (hu (Finset.mem_univ u)).elim
      · rw [if_neg hxv]
        apply Finset.sum_eq_zero
        intro y _
        have h1 : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hxu h1
          · exact hxv h1
        unfold J_with
        rw [if_neg h1, if_neg h1]; ring
  simp_rw [hrow]
  rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ u), Finset.sum_singleton]
  have hsecond : ∑ x ∈ Finset.univ.filter (· ≠ u),
      (if x = v then J₁ * spin (σ v) * spin (σ u) else 0) = J₁ * spin (σ v) * spin (σ u) := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro x _ hxv; rw [if_neg hxv]
    · intro hv; simp [huv.symm] at hv
  rw [hsecond]; ring

include hsym hleaf hhv in
lemma hamiltonian_zero_indep_leaf (σ : Config V) (b : Bool) :
    hamiltonian (J_with J u v 0) h (upd σ v b) = hamiltonian (J_with J u v 0) h σ := by
  have hzero_v : ∀ w, J_with J u v 0 v w = 0 := by
    intro w
    unfold J_with
    by_cases hwu : w = u
    · subst hwu; simp
    · have h1 : ¬ ((v = u ∧ w = v) ∨ (v = v ∧ w = u)) := by
        rintro (⟨rfl, rfl⟩ | ⟨_, hw⟩)
        · exact hwu rfl
        · exact hwu hw
      rw [if_neg h1, hleaf w hwu]
  have hzero_w : ∀ w, J_with J u v 0 w v = 0 := fun w => by
    rw [J_with_symm hsym u v 0 w v]; exact hzero_v w
  unfold hamiltonian
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hxv : x = v
    · subst hxv; simp [hhv]
    · rw [upd_of_ne σ hxv]
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hxv : x = v
    · subst hxv; simp [hzero_v]
    · by_cases hyv : y = v
      · subst hyv; simp [hzero_w]
      · rw [upd_of_ne σ hxv, upd_of_ne σ hyv]

include hsym hleaf hhv huv in
lemma Z_J_with (J₁ : ℝ) :
    Z (J_with J u v J₁) h = Real.cosh J₁ * Z (J_with J u v 0) h := by
  unfold Z gibbsWeight
  rw [sum_config_split_site v]
  have hterm : ∀ σ : Config V,
      Real.exp (hamiltonian (J_with J u v J₁) h (upd σ v true)) +
      Real.exp (hamiltonian (J_with J u v J₁) h (upd σ v false)) =
      2 * Real.cosh J₁ * Real.exp (hamiltonian (J_with J u v 0) h σ) := by
    intro σ
    rw [hamiltonian_J_with J h u v huv J₁, hamiltonian_J_with J h u v huv J₁,
        hamiltonian_zero_indep_leaf J h u v hsym hleaf hhv,
        hamiltonian_zero_indep_leaf J h u v hsym hleaf hhv]
    simp only [upd_self, upd_of_ne σ huv, spin_true, spin_false, Real.exp_add, Real.cosh_eq]
    cases σ u <;> simp only [spin_true, spin_false, mul_one, mul_neg_one, neg_neg] <;> ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

include hsym hleaf hhv huv in
lemma gibbsProb_J_with_upd (J₁ : ℝ) (σ : Config V) (b : Bool) :
    gibbsProb (J_with J u v J₁) h (upd σ v b) =
      gibbsProb (J_with J u v 0) h σ *
        (Real.exp (J₁ * spin (σ u) * spin b) / Real.cosh J₁) := by
  unfold gibbsProb gibbsWeight
  rw [hamiltonian_J_with J h u v huv, hamiltonian_zero_indep_leaf J h u v hsym hleaf hhv,
      upd_self, upd_of_ne σ huv, Real.exp_add, Z_J_with J h u v hsym huv hleaf hhv]
  have hZ : Z (J_with J u v 0) h ≠ 0 := (Z_pos _ _).ne'
  have hc : Real.cosh J₁ ≠ 0 := (Real.cosh_pos J₁).ne'
  field_simp

include hsym huv hleaf hhv in
theorem expect_fTilde (J₀ J₁ : ℝ) (f : Config V → ℝ) :
    expect (J_with J u v J₁) h (fTilde J₀ J₁ u v f) =
      expect (J_with J u v 0) h (aCoef J₀ u v f) := by
  unfold expect
  rw [sum_config_split_site v]
  have hterm : ∀ σ : Config V,
      gibbsProb (J_with J u v J₁) h (upd σ v true) * fTilde J₀ J₁ u v f (upd σ v true) +
      gibbsProb (J_with J u v J₁) h (upd σ v false) * fTilde J₀ J₁ u v f (upd σ v false) =
      2 * (gibbsProb (J_with J u v 0) h σ * aCoef J₀ u v f σ) := by
    intro σ
    rw [gibbsProb_J_with_upd J h u v hsym huv hleaf hhv,
        gibbsProb_J_with_upd J h u v hsym huv hleaf hhv]
    unfold fTilde
    rw [aCoef_upd_leaf J₀ huv f σ true, aCoef_upd_leaf J₀ huv f σ false,
        bCoef_upd_leaf J₀ v f σ true, bCoef_upd_leaf J₀ v f σ false,
        upd_self, upd_self, upd_of_ne σ huv, upd_of_ne σ huv, spin_true, spin_false]
    have ho := leaf_ortho_mean J₁ (σ u) (aCoef J₀ u v f σ) (bCoef J₀ v f σ)
    calc _ = gibbsProb (J_with J u v 0) h σ *
          ((Real.exp (J₁ * spin (σ u) * 1) / Real.cosh J₁) *
            (aCoef J₀ u v f σ + bCoef J₀ v f σ * (Real.cosh J₁ - spin (σ u) * Real.sinh J₁)) +
           (Real.exp (J₁ * spin (σ u) * -1) / Real.cosh J₁) *
            (aCoef J₀ u v f σ + bCoef J₀ v f σ * (-Real.cosh J₁ - spin (σ u) * Real.sinh J₁))) := by
            ring
      _ = gibbsProb (J_with J u v 0) h σ * (2 * aCoef J₀ u v f σ) := by rw [ho]
      _ = _ := by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

include hsym huv hleaf hhv in
theorem secondMoment_fTilde (J₀ J₁ : ℝ) (f : Config V → ℝ) :
    expect (J_with J u v J₁) h (fun σ => (fTilde J₀ J₁ u v f σ) ^ 2) =
      expect (J_with J u v 0) h (fun σ => (aCoef J₀ u v f σ) ^ 2 + (bCoef J₀ v f σ) ^ 2) := by
  unfold expect
  rw [sum_config_split_site v]
  have hterm : ∀ σ : Config V,
      gibbsProb (J_with J u v J₁) h (upd σ v true) * (fTilde J₀ J₁ u v f (upd σ v true)) ^ 2 +
      gibbsProb (J_with J u v J₁) h (upd σ v false) * (fTilde J₀ J₁ u v f (upd σ v false)) ^ 2 =
      2 * (gibbsProb (J_with J u v 0) h σ * ((aCoef J₀ u v f σ) ^ 2 + (bCoef J₀ v f σ) ^ 2)) := by
    intro σ
    rw [gibbsProb_J_with_upd J h u v hsym huv hleaf hhv,
        gibbsProb_J_with_upd J h u v hsym huv hleaf hhv]
    unfold fTilde
    rw [aCoef_upd_leaf J₀ huv f σ true, aCoef_upd_leaf J₀ huv f σ false,
        bCoef_upd_leaf J₀ v f σ true, bCoef_upd_leaf J₀ v f σ false,
        upd_self, upd_self, upd_of_ne σ huv, upd_of_ne σ huv, spin_true, spin_false]
    have ho := leaf_ortho_sq J₁ (σ u) (aCoef J₀ u v f σ) (bCoef J₀ v f σ)
    calc _ = gibbsProb (J_with J u v 0) h σ *
          ((Real.exp (J₁ * spin (σ u) * 1) / Real.cosh J₁) *
            (aCoef J₀ u v f σ + bCoef J₀ v f σ * (Real.cosh J₁ - spin (σ u) * Real.sinh J₁)) ^ 2 +
           (Real.exp (J₁ * spin (σ u) * -1) / Real.cosh J₁) *
            (aCoef J₀ u v f σ + bCoef J₀ v f σ * (-Real.cosh J₁ - spin (σ u) * Real.sinh J₁)) ^ 2) := by
            ring
      _ = gibbsProb (J_with J u v 0) h σ * (2 * (aCoef J₀ u v f σ ^ 2 + bCoef J₀ v f σ ^ 2)) := by
            rw [ho]
      _ = _ := by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

include hsym huv hleaf hhv in
theorem variance_fTilde (J₀ J₁ : ℝ) (f : Config V → ℝ) :
    variance (J_with J u v J₁) h (fTilde J₀ J₁ u v f) =
      variance (J_with J u v J₀) h f := by
  rw [variance_eq_secondMoment_sub_sq, variance_eq_secondMoment_sub_sq,
      secondMoment_fTilde J h u v hsym huv hleaf hhv,
      expect_fTilde J h u v hsym huv hleaf hhv]
  have h0 : f = fTilde J₀ J₀ u v f := funext fun σ => (fTilde_self J₀ u v f σ).symm
  conv_rhs => rw [h0]
  rw [secondMoment_fTilde J h u v hsym huv hleaf hhv,
      expect_fTilde J h u v hsym huv hleaf hhv]

include huv hleaf hhv in
lemma localField_leaf (J₁ : ℝ) (σ : Config V) :
    localField (J_with J u v J₁) h σ v = J₁ * spin (σ u) := by
  unfold localField
  rw [hhv, zero_add, Finset.sum_eq_single u]
  · simp [J_with]
  · intro w _ hwu
    unfold J_with
    have h1 : ¬ ((v = u ∧ w = v) ∨ (v = v ∧ w = u)) := by
      rintro (⟨hvu, _⟩ | ⟨_, h⟩)
      · exact huv hvu.symm
      · exact hwu h
    rw [if_neg h1, hleaf w hwu, zero_mul]
  · intro hu; exact (hu (Finset.mem_univ u)).elim

include hsym hdiag huv hleaf hhv in
theorem dirichletSite_leaf_fTilde (J₀ J₁ : ℝ) (f : Config V → ℝ) :
    dirichletSite (J_with J u v J₁) h v (fTilde J₀ J₁ u v f) =
      expect (J_with J u v 0) h (fun σ => (bCoef J₀ v f σ) ^ 2) := by
  rw [dirichletSite_split (J_with_symm hsym u v J₁) (J_with_diag hdiag huv J₁)]
  unfold expect
  have hterm : ∀ σ : Config V,
      (gibbsProb (J_with J u v J₁) h (upd σ v true) +
       gibbsProb (J_with J u v J₁) h (upd σ v false)) /
        (2 * (Real.cosh (localField (J_with J u v J₁) h σ v)) ^ 2) *
      (fTilde J₀ J₁ u v f (upd σ v true) - fTilde J₀ J₁ u v f (upd σ v false)) ^ 2 =
      4 * (gibbsProb (J_with J u v 0) h σ * (bCoef J₀ v f σ) ^ 2) := by
    intro σ
    rw [localField_leaf J h u v huv hleaf hhv,
        gibbsProb_J_with_upd J h u v hsym huv hleaf hhv,
        gibbsProb_J_with_upd J h u v hsym huv hleaf hhv]
    unfold fTilde
    rw [aCoef_upd_leaf J₀ huv f σ true, aCoef_upd_leaf J₀ huv f σ false,
        bCoef_upd_leaf J₀ v f σ true, bCoef_upd_leaf J₀ v f σ false,
        upd_self, upd_self, upd_of_ne σ huv, upd_of_ne σ huv, spin_true, spin_false]
    have he : 0 < Real.exp J₁ := Real.exp_pos J₁
    cases σ u <;> simp only [spin_false, spin_true, mul_neg_one, mul_one, Real.cosh_neg] <;>
      (rw [Real.cosh_eq, Real.exp_neg]; field_simp; ring)
  simp_rw [hterm, ← Finset.mul_sum]
  ring

lemma localField_other (J₁ : ℝ) {x : V} (hxu : x ≠ u) (hxv : x ≠ v) (σ : Config V) :
    localField (J_with J u v J₁) h σ x = localField (J_with J u v 0) h σ x := by
  unfold localField
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  unfold J_with
  have h1 : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hxu h1
    · exact hxv h1
  rw [if_neg h1, if_neg h1]

include hsym hleaf in
lemma localField_other_indep_leaf {x : V} (hxu : x ≠ u) (hxv : x ≠ v) (σ : Config V) (b : Bool) :
    localField (J_with J u v 0) h (upd σ v b) x = localField (J_with J u v 0) h σ x := by
  unfold localField
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  by_cases hyv : y = v
  · rw [hyv, J_with_symm hsym u v 0]
    unfold J_with
    have h1 : ¬ ((v = u ∧ x = v) ∨ (v = v ∧ x = u)) := by
      rintro (⟨_, h2⟩ | ⟨_, h2⟩)
      · exact hxv h2
      · exact hxu h2
    rw [if_neg h1, hleaf x hxu, zero_mul, zero_mul]
  · rw [upd_of_ne σ hyv]

include hsym huv hleaf hhv in
theorem dirichletSite_other_fTilde (J₀ J₁ : ℝ) {x : V} (hxu : x ≠ u) (hxv : x ≠ v)
    (f : Config V → ℝ) :
    dirichletSite (J_with J u v J₁) h x (fTilde J₀ J₁ u v f) =
      dirichletSite (J_with J u v J₀) h x f := by
  have hconst : ∀ J₂ : ℝ,
      dirichletSite (J_with J u v J₂) h x (fTilde J₀ J₂ u v f) =
      (1 / 2 : ℝ) * ∑ σ : Config V,
        gibbsProb (J_with J u v 0) h σ * flipRate (J_with J u v 0) h x σ *
        ((aCoef J₀ u v f σ - aCoef J₀ u v f (flip σ x)) ^ 2 +
         (bCoef J₀ v f σ - bCoef J₀ v f (flip σ x)) ^ 2) := by
    intro J₂
    unfold dirichletSite
    rw [sum_config_split_site v]
    have hterm : ∀ σ : Config V,
        gibbsProb (J_with J u v J₂) h (upd σ v true) *
          flipRate (J_with J u v J₂) h x (upd σ v true) *
          (fTilde J₀ J₂ u v f (upd σ v true) - fTilde J₀ J₂ u v f (flip (upd σ v true) x)) ^ 2 +
        gibbsProb (J_with J u v J₂) h (upd σ v false) *
          flipRate (J_with J u v J₂) h x (upd σ v false) *
          (fTilde J₀ J₂ u v f (upd σ v false) - fTilde J₀ J₂ u v f (flip (upd σ v false) x)) ^ 2 =
        2 * (gibbsProb (J_with J u v 0) h σ * flipRate (J_with J u v 0) h x σ *
          ((aCoef J₀ u v f σ - aCoef J₀ u v f (flip σ x)) ^ 2 +
           (bCoef J₀ v f σ - bCoef J₀ v f (flip σ x)) ^ 2)) := by
      intro σ
      have hfr : ∀ b : Bool,
          flipRate (J_with J u v J₂) h x (upd σ v b) = flipRate (J_with J u v 0) h x σ := by
        intro b
        unfold flipRate
        rw [upd_of_ne σ hxv, localField_other J h u v J₂ hxu hxv,
            localField_other_indep_leaf J h u v hsym hleaf hxu hxv]
      rw [hfr true, hfr false,
          gibbsProb_J_with_upd J h u v hsym huv hleaf hhv,
          gibbsProb_J_with_upd J h u v hsym huv hleaf hhv,
          flip_upd_ne σ hxv.symm true, flip_upd_ne σ hxv.symm false]
      unfold fTilde
      rw [aCoef_upd_leaf J₀ huv f σ true, aCoef_upd_leaf J₀ huv f σ false,
          aCoef_upd_leaf J₀ huv f (flip σ x) true, aCoef_upd_leaf J₀ huv f (flip σ x) false,
          bCoef_upd_leaf J₀ v f σ true, bCoef_upd_leaf J₀ v f σ false,
          bCoef_upd_leaf J₀ v f (flip σ x) true, bCoef_upd_leaf J₀ v f (flip σ x) false,
          upd_self, upd_self, upd_self, upd_self, upd_of_ne σ huv, upd_of_ne σ huv,
          upd_of_ne (flip σ x) huv, upd_of_ne (flip σ x) huv]
      have hfu : flip σ x u = σ u := by unfold flip; exact upd_of_ne σ hxu.symm _
      rw [hfu, spin_true, spin_false]
      have hsq := leaf_ortho_sq J₂ (σ u)
        (aCoef J₀ u v f σ - aCoef J₀ u v f (flip σ x))
        (bCoef J₀ v f σ - bCoef J₀ v f (flip σ x))
      have he1 : J₂ * spin (σ u) * 1 = J₂ * spin (σ u) := by ring
      have he2 : J₂ * spin (σ u) * -1 = -(J₂ * spin (σ u)) := by ring
      rw [he1, he2] at hsq
      rw [he1, he2]
      calc _ = gibbsProb (J_with J u v 0) h σ * flipRate (J_with J u v 0) h x σ *
            ((Real.exp (J₂ * spin (σ u)) / Real.cosh J₂) *
              ((aCoef J₀ u v f σ - aCoef J₀ u v f (flip σ x)) +
               (bCoef J₀ v f σ - bCoef J₀ v f (flip σ x)) * (Real.cosh J₂ - spin (σ u) * Real.sinh J₂)) ^ 2 +
             (Real.exp (-(J₂ * spin (σ u))) / Real.cosh J₂) *
              ((aCoef J₀ u v f σ - aCoef J₀ u v f (flip σ x)) +
               (bCoef J₀ v f σ - bCoef J₀ v f (flip σ x)) * (-Real.cosh J₂ - spin (σ u) * Real.sinh J₂)) ^ 2) := by
              ring
        _ = _ := by rw [hsq]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  rw [hconst J₁]
  have h0 : f = fTilde J₀ J₀ u v f := funext fun σ => (fTilde_self J₀ u v f σ).symm
  conv_rhs => rw [h0]
  rw [hconst J₀]

include huv in
lemma localField_hub (J₁ : ℝ) (σ : Config V) :
    localField (J_with J u v J₁) h σ u =
      localField (J_with J u v 0) h σ u + J₁ * spin (σ v) := by
  unfold localField
  suffices hdiff :
      (∑ y : V, J_with J u v J₁ u y * spin (σ y)) -
      (∑ y : V, J_with J u v 0 u y * spin (σ y)) = J₁ * spin (σ v) by linarith
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
  · simp [J_with]
  · intro y _ hyv
    have h1 : ¬ ((u = u ∧ y = v) ∨ (u = v ∧ y = u)) := by
      rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
      · exact hyv rfl
      · exact huv h1
    unfold J_with
    rw [if_neg h1, if_neg h1]; ring
  · intro hv; exact (hv (Finset.mem_univ v)).elim

lemma localField_hub_zero_indep_leaf (σ : Config V) (b : Bool) :
    localField (J_with J u v 0) h (upd σ v b) u = localField (J_with J u v 0) h σ u := by
  unfold localField
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  by_cases hyv : y = v
  · rw [hyv]; simp [J_with]
  · rw [upd_of_ne σ hyv]

include hsym hdiag huv hleaf hhv in
theorem dirichletSite_hub_fTilde (J₀ J₁ : ℝ) (f : Config V → ℝ) :
    dirichletSite (J_with J u v J₁) h u (fTilde J₀ J₁ u v f) =
      (1 / 8 : ℝ) * ∑ σ : Config V,
        ((gibbsProb (J_with J u v 0) h (upd σ u true) +
          gibbsProb (J_with J u v 0) h (upd σ u false)) /
            Real.cosh (localField (J_with J u v 0) h σ u)) *
        leafBlock (localField (J_with J u v 0) h σ u) J₁
          (aCoef J₀ u v f (upd σ u true) - aCoef J₀ u v f (upd σ u false))
          (bCoef J₀ v f (upd σ u true))
          (bCoef J₀ v f (upd σ u false)) := by
  rw [dirichletSite_split (J_with_symm hsym u v J₁) (J_with_diag hdiag huv J₁)]
  rw [sum_config_split_site v]
  have hterm : ∀ σ : Config V,
      let hr := localField (J_with J u v 0) h σ u
      let W0 := gibbsProb (J_with J u v 0) h (upd σ u true) +
                gibbsProb (J_with J u v 0) h (upd σ u false)
      (gibbsProb (J_with J u v J₁) h (upd (upd σ v true) u true) +
       gibbsProb (J_with J u v J₁) h (upd (upd σ v true) u false)) /
        (2 * (Real.cosh (localField (J_with J u v J₁) h (upd σ v true) u)) ^ 2) *
        (fTilde J₀ J₁ u v f (upd (upd σ v true) u true) -
         fTilde J₀ J₁ u v f (upd (upd σ v true) u false)) ^ 2 +
      (gibbsProb (J_with J u v J₁) h (upd (upd σ v false) u true) +
       gibbsProb (J_with J u v J₁) h (upd (upd σ v false) u false)) /
        (2 * (Real.cosh (localField (J_with J u v J₁) h (upd σ v false) u)) ^ 2) *
        (fTilde J₀ J₁ u v f (upd (upd σ v false) u true) -
         fTilde J₀ J₁ u v f (upd (upd σ v false) u false)) ^ 2 =
      (W0 / Real.cosh hr) *
        leafBlock hr J₁
          (aCoef J₀ u v f (upd σ u true) - aCoef J₀ u v f (upd σ u false))
          (bCoef J₀ v f (upd σ u true))
          (bCoef J₀ v f (upd σ u false)) := by
    intro σ hr W0
    have hlf_t : localField (J_with J u v J₁) h (upd σ v true) u = hr + J₁ := by
      rw [localField_hub J h u v huv,
          localField_hub_zero_indep_leaf J h u v, upd_self, spin_true, mul_one]
    have hlf_f : localField (J_with J u v J₁) h (upd σ v false) u = hr - J₁ := by
      rw [localField_hub J h u v huv,
          localField_hub_zero_indep_leaf J h u v, upd_self, spin_false]
      ring
    rw [hlf_t, hlf_f]
    have hcomm : ∀ bu bv : Bool, upd (upd σ v bv) u bu = upd (upd σ u bu) v bv :=
      fun bu bv => upd_comm σ huv.symm bv bu
    simp_rw [hcomm]
    have hft_t :
        fTilde J₀ J₁ u v f (upd (upd σ u true) v true) -
        fTilde J₀ J₁ u v f (upd (upd σ u false) v true) =
        vp J₁ (aCoef J₀ u v f (upd σ u true) - aCoef J₀ u v f (upd σ u false))
              (bCoef J₀ v f (upd σ u true)) (bCoef J₀ v f (upd σ u false)) := by
      unfold fTilde vp
      rw [aCoef_upd_leaf J₀ huv f _ true, aCoef_upd_leaf J₀ huv f _ true,
          bCoef_upd_leaf J₀ v f _ true, bCoef_upd_leaf J₀ v f _ true,
          upd_self, upd_self, upd_of_ne _ huv, upd_of_ne _ huv,
          upd_self, upd_self, spin_true, spin_false, Real.cosh_eq, Real.sinh_eq]
      ring
    have hft_f :
        fTilde J₀ J₁ u v f (upd (upd σ u true) v false) -
        fTilde J₀ J₁ u v f (upd (upd σ u false) v false) =
        vm J₁ (aCoef J₀ u v f (upd σ u true) - aCoef J₀ u v f (upd σ u false))
              (bCoef J₀ v f (upd σ u true)) (bCoef J₀ v f (upd σ u false)) := by
      unfold fTilde vm
      rw [aCoef_upd_leaf J₀ huv f _ false, aCoef_upd_leaf J₀ huv f _ false,
          bCoef_upd_leaf J₀ v f _ false, bCoef_upd_leaf J₀ v f _ false,
          upd_self, upd_self, upd_of_ne _ huv, upd_of_ne _ huv,
          upd_self, upd_self, spin_true, spin_false, Real.cosh_eq, Real.sinh_eq]
      ring
    rw [hft_t, hft_f]
    have hratio : gibbsProb (J_with J u v 0) h (upd σ u true) =
        gibbsProb (J_with J u v 0) h (upd σ u false) * Real.exp (2 * hr) := by
      unfold gibbsProb gibbsWeight
      have hd := hamiltonian_upd_diff (J_with_symm hsym u v 0) (J_with_diag hdiag huv 0) h σ u
      have heq : hamiltonian (J_with J u v 0) h (upd σ u true) =
          hamiltonian (J_with J u v 0) h (upd σ u false) + 2 * hr := by linarith
      rw [heq, Real.exp_add, mul_div_right_comm]
    have hwt : ∀ bv : Bool,
        (gibbsProb (J_with J u v J₁) h (upd (upd σ u true) v bv) +
         gibbsProb (J_with J u v J₁) h (upd (upd σ u false) v bv)) /
          (2 * (Real.cosh (hr + J₁ * spin bv)) ^ 2) =
        (W0 / Real.cosh hr) * (1 / (2 * Real.cosh J₁ * Real.cosh (hr + J₁ * spin bv))) := by
      intro bv
      rw [gibbsProb_J_with_upd J h u v hsym huv hleaf hhv,
          gibbsProb_J_with_upd J h u v hsym huv hleaf hhv,
          upd_self, upd_self, spin_true, spin_false]
      dsimp only [W0]
      rw [hratio]
      have hcJ : Real.cosh J₁ ≠ 0 := (Real.cosh_pos J₁).ne'
      have hchr : Real.cosh hr ≠ 0 := (Real.cosh_pos hr).ne'
      have hcsum : Real.cosh (hr + J₁ * spin bv) ≠ 0 := (Real.cosh_pos _).ne'
      have he1 : Real.exp (2 * hr) = Real.exp hr * Real.exp hr := by rw [two_mul, Real.exp_add]
      have he3 : Real.exp (hr + J₁ * spin bv) = Real.exp hr * Real.exp (J₁ * spin bv) :=
        Real.exp_add hr _
      have he4 : Real.exp (-(hr + J₁ * spin bv)) = Real.exp (-hr) * Real.exp (-(J₁ * spin bv)) := by
        rw [neg_add, Real.exp_add]
      have hneg : J₁ * -1 * spin bv = -(J₁ * spin bv) := by ring
      have hpos : J₁ * 1 * spin bv = J₁ * spin bv := by ring
      rw [hneg, hpos, Real.cosh_eq hr, Real.cosh_eq (hr + J₁ * spin bv), he1, he3, he4, Real.exp_neg hr]
      have hexp_pos : 0 < Real.exp hr := Real.exp_pos hr
      have hexp_s : 0 < Real.exp (J₁ * spin bv) := Real.exp_pos _
      rw [Real.exp_neg (J₁ * spin bv)]
      field_simp
    have hwt_t := hwt true
    have hwt_f := hwt false
    simp only [spin_true, spin_false, mul_one, mul_neg_one] at hwt_t hwt_f
    rw [← sub_eq_add_neg] at hwt_f
    rw [hwt_t, hwt_f]
    unfold leafBlock wp wm
    ring
  simp_rw [hterm]
  ring

include hsym hdiag huv hleaf hhv in
/-- Main variational derivative theorem: for ANY monotone function `f` and ANY `J₀ ≥ 0`,
the Dirichlet form along `fTilde J₀ J₁ u v f` has derivative `d ≤ 0` at `J₁ = J₀`. -/
theorem exists_hasDerivAt_dirichletForm_fTilde_nonpos {J₀ : ℝ} (hJ₀ : 0 ≤ J₀)
    {f : Config V → ℝ} (hf : Monotone f) :
    ∃ d : ℝ, d ≤ 0 ∧
      HasDerivAt (fun J₁ => dirichletForm (J_with J u v J₁) h (fTilde J₀ J₁ u v f)) d J₀ := by
  let D : ℝ :=
    (1 / 8 : ℝ) * ∑ σ : Config V,
      ((gibbsProb (J_with J u v 0) h (upd σ u true) +
        gibbsProb (J_with J u v 0) h (upd σ u false)) /
          Real.cosh (localField (J_with J u v 0) h σ u)) *
      leafBlockDeriv (localField (J_with J u v 0) h σ u) J₀
        (aCoef J₀ u v f (upd σ u true) - aCoef J₀ u v f (upd σ u false))
        (bCoef J₀ v f (upd σ u true))
        (bCoef J₀ v f (upd σ u false))
  refine ⟨D, ?_, ?_⟩
  · apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    apply Finset.sum_nonpos
    intro σ _
    apply mul_nonpos_of_nonneg_of_nonpos
    · have h1 := gibbsProb_pos (J_with J u v 0) h (upd σ u true)
      have h2 := gibbsProb_pos (J_with J u v 0) h (upd σ u false)
      have h3 := Real.cosh_pos (localField (J_with J u v 0) h σ u)
      positivity
    · set fpp := f (upd (upd σ u true) v true)
      set fpm := f (upd (upd σ u true) v false)
      set fmp := f (upd (upd σ u false) v true)
      set fmm := f (upd (upd σ u false) v false)
      have hle1 : fmm ≤ fmp := hf (fun w => by
        by_cases hwv : w = v
        · subst hwv; simp [upd]
        · simp [upd, hwv])
      have hle2 : fmm ≤ fpm := hf (fun w => by
        by_cases hwv : w = v
        · subst hwv; simp [upd]
        · by_cases hwu : w = u
          · subst hwu; simp [upd, hwv]
          · simp [upd, hwv, hwu])
      have hle3 : fmp ≤ fpp := hf (fun w => by
        by_cases hwv : w = v
        · subst hwv; simp [upd]
        · by_cases hwu : w = u
          · subst hwu; simp [upd, hwv]
          · simp [upd, hwv, hwu])
      have hle4 : fpm ≤ fpp := hf (fun w => by
        by_cases hwv : w = v
        · subst hwv; simp [upd]
        · simp [upd, hwv])
      have hmain := leafBlockDeriv_monotone_nonpos
        (h := localField (J_with J u v 0) h σ u) hJ₀ hle1 hle2 hle3 hle4
      have hap : aCoef J₀ u v f (upd σ u true) =
          (Real.exp J₀ / (2 * Real.cosh J₀)) * fpp +
          (Real.exp (-J₀) / (2 * Real.cosh J₀)) * fpm := by
        unfold aCoef pPlus pMinus
        rw [upd_self, spin_true, mul_one]
      have ham : aCoef J₀ u v f (upd σ u false) =
          (Real.exp (-J₀) / (2 * Real.cosh J₀)) * fmp +
          (Real.exp J₀ / (2 * Real.cosh J₀)) * fmm := by
        unfold aCoef pPlus pMinus
        rw [upd_self, spin_false, mul_neg_one, Real.cosh_neg, neg_neg]
      have hbp : bCoef J₀ v f (upd σ u true) = (fpp - fpm) / (2 * Real.cosh J₀) := rfl
      have hbm : bCoef J₀ v f (upd σ u false) = (fmp - fmm) / (2 * Real.cosh J₀) := rfl
      rw [hap, ham, hbp, hbm]
      exact hmain
  · have hsum : HasDerivAt
        (fun J₁ => ∑ x : V, dirichletSite (J_with J u v J₁) h x (fTilde J₀ J₁ u v f))
        (∑ x : V, if x = u then D else 0) J₀ := by
      apply HasDerivAt.fun_sum
      intro x _
      by_cases hxu : x = u
      · rw [hxu, if_pos rfl]
        have heq : (fun J₁ => dirichletSite (J_with J u v J₁) h u (fTilde J₀ J₁ u v f)) =
            (fun J₁ => (1 / 8 : ℝ) * ∑ σ : Config V,
              ((gibbsProb (J_with J u v 0) h (upd σ u true) +
                gibbsProb (J_with J u v 0) h (upd σ u false)) /
                  Real.cosh (localField (J_with J u v 0) h σ u)) *
              leafBlock (localField (J_with J u v 0) h σ u) J₁
                (aCoef J₀ u v f (upd σ u true) - aCoef J₀ u v f (upd σ u false))
                (bCoef J₀ v f (upd σ u true))
                (bCoef J₀ v f (upd σ u false))) :=
          funext fun J₁ => dirichletSite_hub_fTilde J h u v hsym hdiag huv hleaf hhv J₀ J₁ f
        rw [heq]
        apply HasDerivAt.const_mul
        apply HasDerivAt.fun_sum
        intro σ _
        exact (hasDerivAt_leafBlock _ J₀ _ _ _).const_mul _
      · rw [if_neg hxu]
        by_cases hxv : x = v
        · rw [hxv]
          have hconst : (fun J₁ => dirichletSite (J_with J u v J₁) h v (fTilde J₀ J₁ u v f)) =
              fun _ => expect (J_with J u v 0) h (fun σ => (bCoef J₀ v f σ) ^ 2) :=
            funext fun J₁ => dirichletSite_leaf_fTilde J h u v hsym hdiag huv hleaf hhv J₀ J₁ f
          rw [hconst]
          exact hasDerivAt_const J₀ _
        · have hconst : (fun J₁ => dirichletSite (J_with J u v J₁) h x (fTilde J₀ J₁ u v f)) =
              fun _ => dirichletSite (J_with J u v J₀) h x f :=
            funext fun J₁ => dirichletSite_other_fTilde J h u v hsym huv hleaf hhv J₀ J₁ hxu hxv f
          rw [hconst]
          exact hasDerivAt_const J₀ _
    simpa [dirichletForm] using hsum

end Leaf

end Model

end IsingLeafMonotonicity
