import IsingLeafMonotonicity.Basic

namespace IsingLeafMonotonicity

open scoped BigOperators

section SpectralGap

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Weighted L² inner product under the Ising Gibbs measure. -/
noncomputable def ip (J : V → V → ℝ) (h : V → ℝ) (f g : Config V → ℝ) : ℝ :=
  ∑ σ : Config V, gibbsProb J h σ * f σ * g σ

lemma ip_symm (J : V → V → ℝ) (h : V → ℝ) (f g : Config V → ℝ) :
    ip J h f g = ip J h g f := by
  unfold ip
  apply Finset.sum_congr rfl
  intro σ _; ring

lemma ip_self_nonneg (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) :
    0 ≤ ip J h f f := by
  unfold ip
  apply Finset.sum_nonneg
  intro σ _
  have hp := gibbsProb_pos J h σ
  nlinarith [sq_nonneg (f σ)]

lemma ip_add_left (J : V → V → ℝ) (h : V → ℝ) (f₁ f₂ g : Config V → ℝ) :
    ip J h (fun σ => f₁ σ + f₂ σ) g = ip J h f₁ g + ip J h f₂ g := by
  unfold ip
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _; ring

lemma ip_add_right (J : V → V → ℝ) (h : V → ℝ) (f g₁ g₂ : Config V → ℝ) :
    ip J h f (fun σ => g₁ σ + g₂ σ) = ip J h f g₁ + ip J h f g₂ := by
  rw [ip_symm, ip_add_left, ip_symm, ip_symm J h g₂ f]

lemma ip_smul_left (J : V → V → ℝ) (h : V → ℝ) (c : ℝ) (f g : Config V → ℝ) :
    ip J h (fun σ => c * f σ) g = c * ip J h f g := by
  unfold ip
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _; ring

lemma ip_smul_right (J : V → V → ℝ) (h : V → ℝ) (c : ℝ) (f g : Config V → ℝ) :
    ip J h f (fun σ => c * g σ) = c * ip J h f g := by
  rw [ip_symm, ip_smul_left, ip_symm]

lemma ip_sub_left (J : V → V → ℝ) (h : V → ℝ) (f₁ f₂ g : Config V → ℝ) :
    ip J h (fun σ => f₁ σ - f₂ σ) g = ip J h f₁ g - ip J h f₂ g := by
  unfold ip
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _; ring

lemma ip_sub_right (J : V → V → ℝ) (h : V → ℝ) (f g₁ g₂ : Config V → ℝ) :
    ip J h f (fun σ => g₁ σ - g₂ σ) = ip J h f g₁ - ip J h f g₂ := by
  rw [ip_symm, ip_sub_left, ip_symm, ip_symm J h g₂ f]

lemma ip_cauchy_schwarz (J : V → V → ℝ) (h : V → ℝ) (f g : Config V → ℝ) :
    (ip J h f g) ^ 2 ≤ ip J h f f * ip J h g g := by
  by_cases hg : ip J h g g = 0
  · have hzero : ∀ σ, g σ = 0 := by
      intro σ
      have hsum : ∑ τ : Config V, gibbsProb J h τ * (g τ) ^ 2 = 0 := by
        convert hg using 1
        unfold ip; apply Finset.sum_congr rfl; intro τ _; ring
      have hterm : gibbsProb J h σ * (g σ) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ =>
          mul_nonneg (gibbsProb_pos J h τ).le (sq_nonneg _))).mp hsum σ (Finset.mem_univ σ)
      have hp : gibbsProb J h σ ≠ 0 := (gibbsProb_pos J h σ).ne'
      have hsq : (g σ) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hp
      exact sq_eq_zero_iff.mp hsq
    have hfg : ip J h f g = 0 := by
      unfold ip; apply Finset.sum_eq_zero; intro σ _; simp [hzero σ]
    rw [hfg, hg]; norm_num
  · have hgpos : 0 < ip J h g g := lt_of_le_of_ne (ip_self_nonneg J h g) (Ne.symm hg)
    set t := -(ip J h f g / ip J h g g)
    have hnn := ip_self_nonneg J h (fun σ => f σ + t * g σ)
    rw [ip_add_left, ip_add_right, ip_add_right, ip_smul_left, ip_smul_right,
        ip_smul_left, ip_smul_right, ip_symm J h g f] at hnn
    have hsimp : ip J h f f + t * ip J h f g + (t * ip J h f g + t * (t * ip J h g g)) =
        ip J h f f - (ip J h f g) ^ 2 / ip J h g g := by
      dsimp only [t]; field_simp; ring
    rw [hsimp] at hnn
    have h1 : (ip J h f g) ^ 2 / ip J h g g ≤ ip J h f f := by linarith
    exact (div_le_iff₀ hgpos).mp h1

lemma variance_eq_ip_sub_const (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) :
    variance J h f = ip J h (fun σ => f σ - expect J h f) (fun σ => f σ - expect J h f) := by
  unfold variance ip
  apply Finset.sum_congr rfl
  intro σ _; ring

lemma variance_eq_ip_of_expect_zero (J : V → V → ℝ) (h : V → ℝ) {f : Config V → ℝ}
    (hf : expect J h f = 0) : variance J h f = ip J h f f := by
  rw [variance_eq_ip_sub_const, hf]
  simp only [sub_zero]

lemma variance_sub_const (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) (c : ℝ) :
    variance J h (fun σ => f σ - c) = variance J h f := by
  have he : expect J h (fun σ => f σ - c) = expect J h f - c := by
    unfold expect
    have h1 : ∀ σ, gibbsProb J h σ * (f σ - c) = gibbsProb J h σ * f σ - c * gibbsProb J h σ := by
      intro σ; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_gibbsProb]
    ring
  unfold variance
  rw [he]
  apply Finset.sum_congr rfl
  intro σ _; ring

lemma variance_smul (J : V → V → ℝ) (h : V → ℝ) (c : ℝ) (f : Config V → ℝ) :
    variance J h (fun σ => c * f σ) = c ^ 2 * variance J h f := by
  have he : expect J h (fun σ => c * f σ) = c * expect J h f := by
    unfold expect
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _; ring
  unfold variance
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _; ring

lemma expect_sub_const (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) (c : ℝ) :
    expect J h (fun σ => f σ - c) = expect J h f - c := by
  unfold expect
  have h1 : ∀ σ, gibbsProb J h σ * (f σ - c) = gibbsProb J h σ * f σ - c * gibbsProb J h σ := by
    intro σ; ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_gibbsProb]
  ring

lemma expect_smul (J : V → V → ℝ) (h : V → ℝ) (c : ℝ) (f : Config V → ℝ) :
    expect J h (fun σ => c * f σ) = c * expect J h f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _; ring

lemma expect_add (J : V → V → ℝ) (h : V → ℝ) (f g : Config V → ℝ) :
    expect J h (fun σ => f σ + g σ) = expect J h f + expect J h g := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _; ring

lemma dirichletSite_nonneg (J : V → V → ℝ) (h : V → ℝ) (x : V) (f : Config V → ℝ) :
    0 ≤ dirichletSite J h x f := by
  unfold dirichletSite
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro σ _
  have hp := gibbsProb_pos J h σ
  have hfr : 0 ≤ flipRate J h x σ := by
    unfold flipRate pPlus pMinus
    split_ifs <;> positivity
  exact mul_nonneg (mul_nonneg hp.le hfr) (sq_nonneg _)

lemma dirichletForm_nonneg (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) :
    0 ≤ dirichletForm J h f :=
  Finset.sum_nonneg fun x _ => dirichletSite_nonneg J h x f

lemma dirichletForm_sub_const (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) (c : ℝ) :
    dirichletForm J h (fun σ => f σ - c) = dirichletForm J h f := by
  unfold dirichletForm dirichletSite
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.sum_congr rfl
  intro σ _; ring

lemma dirichletForm_smul (J : V → V → ℝ) (h : V → ℝ) (c : ℝ) (f : Config V → ℝ) :
    dirichletForm J h (fun σ => c * f σ) = c ^ 2 * dirichletForm J h f := by
  unfold dirichletForm dirichletSite
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, mul_comm (c ^ 2), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _; ring

/-- Continuous-time heat-bath Glauber spectral gap (Rayleigh-quotient infimum). -/
noncomputable def spectralGap (J : V → V → ℝ) (h : V → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ f : Config V → ℝ, variance J h f = 1 ∧ dirichletForm J h f = r }

lemma spectralGap_le_dirichletForm (J : V → V → ℝ) (h : V → ℝ) {f : Config V → ℝ}
    (hf : variance J h f = 1) :
    spectralGap J h ≤ dirichletForm J h f := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨g, _, rfl⟩
    exact dirichletForm_nonneg J h g
  · exact ⟨f, hf, rfl⟩

lemma exists_unit_zero_mean [Nonempty V] (J : V → V → ℝ) (h : V → ℝ) :
    ∃ f : Config V → ℝ, expect J h f = 0 ∧ ip J h f f = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  set g : Config V → ℝ := fun σ => spin (σ x₀) - expect J h (fun τ => spin (τ x₀))
  have hge : expect J h g = 0 := by
    dsimp only [g]; rw [expect_sub_const]; ring
  have hgpos : 0 < ip J h g g := by
    have hnn := ip_self_nonneg J h g
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro h0
    have hsum : ∑ σ : Config V, gibbsProb J h σ * (g σ) ^ 2 = 0 := by
      convert h0 using 1
      unfold ip; apply Finset.sum_congr rfl; intro σ _; ring
    have hzero : ∀ σ, g σ = 0 := fun σ => by
      have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ =>
        mul_nonneg (gibbsProb_pos J h τ).le (sq_nonneg _))).mp hsum σ (Finset.mem_univ σ)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (gibbsProb_pos J h σ).ne')
    have h1 := hzero (fun _ => true)
    have h2 := hzero (fun _ => false)
    dsimp only [g] at h1 h2
    simp only [spin_true, spin_false] at h1 h2
    linarith
  set s := Real.sqrt (ip J h g g)
  have hs : 0 < s := Real.sqrt_pos.mpr hgpos
  refine ⟨fun σ => (1 / s) * g σ, ?_, ?_⟩
  · rw [expect_smul, hge, mul_zero]
  · rw [ip_smul_left, ip_smul_right]
    have hsq : s * s = ip J h g g := Real.mul_self_sqrt hgpos.le
    have hne : s ≠ 0 := hs.ne'
    field_simp
    linarith

lemma spectralGap_le_rayleigh (J : V → V → ℝ) (h : V → ℝ) {f : Config V → ℝ}
    (hv : 0 < variance J h f) :
    spectralGap J h * variance J h f ≤ dirichletForm J h f := by
  set s := Real.sqrt (variance J h f)
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  have h1 : variance J h (fun σ => (1 / s) * f σ) = 1 := by
    rw [variance_smul]
    have hsq : s ^ 2 = variance J h f := Real.sq_sqrt hv.le
    have hne : s ≠ 0 := hs.ne'
    rw [one_div, inv_pow, hsq]
    exact inv_mul_cancel₀ hv.ne'
  have hle := spectralGap_le_dirichletForm J h h1
  rw [dirichletForm_smul, one_div, inv_pow, Real.sq_sqrt hv.le] at hle
  have h2 := mul_le_mul_of_nonneg_right hle hv.le
  rwa [mul_right_comm, inv_mul_cancel₀ hv.ne', one_mul] at h2

lemma spectralGap_mul_ip_le [Nonempty V] (J : V → V → ℝ) (h : V → ℝ) {f : Config V → ℝ}
    (hf : expect J h f = 0) :
    spectralGap J h * ip J h f f ≤ dirichletForm J h f := by
  by_cases h0 : ip J h f f = 0
  · rw [h0, mul_zero]; exact dirichletForm_nonneg J h f
  · have hpos : 0 < ip J h f f := lt_of_le_of_ne (ip_self_nonneg J h f) (Ne.symm h0)
    rw [← variance_eq_ip_of_expect_zero J h hf] at hpos ⊢
    exact spectralGap_le_rayleigh J h hpos

/-! ### Single-site heat-bath conditional expectation operator `K_site` -/

noncomputable def K_site (J : V → V → ℝ) (h : V → ℝ) (x : V) (f : Config V → ℝ) (σ : Config V) : ℝ :=
  pPlus (localField J h σ x) * f (upd σ x true) +
  pMinus (localField J h σ x) * f (upd σ x false)

lemma K_site_upd_self {J : V → V → ℝ} (hdiag : ∀ x, J x x = 0) (h : V → ℝ)
    (x : V) (f : Config V → ℝ) (σ : Config V) (b : Bool) :
    K_site J h x f (upd σ x b) = K_site J h x f σ := by
  unfold K_site
  rw [localField_upd_self hdiag, upd_upd, upd_upd]

lemma gibbsProb_pair_pPlus {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x) (hdiag : ∀ x, J x x = 0)
    (h : V → ℝ) (x : V) (σ : Config V) :
    gibbsProb J h (upd σ x true) =
      (gibbsProb J h (upd σ x true) + gibbsProb J h (upd σ x false)) *
        pPlus (localField J h σ x) := by
  set t := localField J h σ x
  have hdiff : hamiltonian J h (upd σ x true) = hamiltonian J h (upd σ x false) + 2 * t := by
    linarith [hamiltonian_upd_diff hsym hdiag h σ x]
  unfold gibbsProb gibbsWeight pPlus
  rw [hdiff, Real.exp_add]
  have hZ : Z J h ≠ 0 := (Z_pos J h).ne'
  have het : 0 < Real.exp t := Real.exp_pos t
  have hex : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
  rw [hex, Real.cosh_eq, Real.exp_neg]
  field_simp

lemma gibbsProb_pair_pMinus {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x) (hdiag : ∀ x, J x x = 0)
    (h : V → ℝ) (x : V) (σ : Config V) :
    gibbsProb J h (upd σ x false) =
      (gibbsProb J h (upd σ x true) + gibbsProb J h (upd σ x false)) *
        pMinus (localField J h σ x) := by
  have h1 := gibbsProb_pair_pPlus hsym hdiag h x σ
  have h2 := pPlus_add_pMinus (localField J h σ x)
  linear_combination -h1 - (gibbsProb J h (upd σ x true) + gibbsProb J h (upd σ x false)) * h2

lemma expect_K_site {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x) (hdiag : ∀ x, J x x = 0)
    (h : V → ℝ) (x : V) (f : Config V → ℝ) :
    expect J h (K_site J h x f) = expect J h f := by
  unfold expect
  conv_lhs => rw [sum_config_split_site x]
  conv_rhs => rw [sum_config_split_site x]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [K_site_upd_self hdiag, K_site_upd_self hdiag]
  have hp := gibbsProb_pair_pPlus hsym hdiag h x σ
  have hm := gibbsProb_pair_pMinus hsym hdiag h x σ
  unfold K_site
  linear_combination -f (upd σ x true) * hp - f (upd σ x false) * hm

lemma ip_K_site_symm {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x) (hdiag : ∀ x, J x x = 0)
    (h : V → ℝ) (x : V) (f g : Config V → ℝ) :
    ip J h f (K_site J h x g) = ip J h (K_site J h x f) g := by
  unfold ip
  conv_lhs => rw [sum_config_split_site x]
  conv_rhs => rw [sum_config_split_site x]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [K_site_upd_self hdiag, K_site_upd_self hdiag, K_site_upd_self hdiag, K_site_upd_self hdiag]
  have hp := gibbsProb_pair_pPlus hsym hdiag h x σ
  have hm := gibbsProb_pair_pMinus hsym hdiag h x σ
  unfold K_site
  linear_combination
    (f (upd σ x true) * (pPlus (localField J h σ x) * g (upd σ x true) +
       pMinus (localField J h σ x) * g (upd σ x false)) -
     g (upd σ x true) * (pPlus (localField J h σ x) * f (upd σ x true) +
       pMinus (localField J h σ x) * f (upd σ x false))) * hp +
    (f (upd σ x false) * (pPlus (localField J h σ x) * g (upd σ x true) +
       pMinus (localField J h σ x) * g (upd σ x false)) -
     g (upd σ x false) * (pPlus (localField J h σ x) * f (upd σ x true) +
       pMinus (localField J h σ x) * f (upd σ x false))) * hm

lemma ip_K_site_nonneg {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x) (hdiag : ∀ x, J x x = 0)
    (h : V → ℝ) (x : V) (f : Config V → ℝ) :
    0 ≤ ip J h f (K_site J h x f) := by
  unfold ip
  rw [sum_config_split_site x]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro σ _
  rw [K_site_upd_self hdiag, K_site_upd_self hdiag]
  have hp := gibbsProb_pair_pPlus hsym hdiag h x σ
  have hm := gibbsProb_pair_pMinus hsym hdiag h x σ
  have heq : gibbsProb J h (upd σ x true) * f (upd σ x true) * K_site J h x f σ +
      gibbsProb J h (upd σ x false) * f (upd σ x false) * K_site J h x f σ =
      (gibbsProb J h (upd σ x true) + gibbsProb J h (upd σ x false)) * (K_site J h x f σ) ^ 2 := by
    unfold K_site
    linear_combination
      (f (upd σ x true) * (pPlus (localField J h σ x) * f (upd σ x true) +
         pMinus (localField J h σ x) * f (upd σ x false))) * hp +
      (f (upd σ x false) * (pPlus (localField J h σ x) * f (upd σ x true) +
         pMinus (localField J h σ x) * f (upd σ x false))) * hm
  rw [heq]
  have h1 := gibbsProb_pos J h (upd σ x true)
  have h2 := gibbsProb_pos J h (upd σ x false)
  nlinarith [sq_nonneg (K_site J h x f σ)]

lemma ip_sub_K_site {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x) (hdiag : ∀ x, J x x = 0)
    (h : V → ℝ) (x : V) (f : Config V → ℝ) :
    ip J h f (fun σ => f σ - K_site J h x f σ) = dirichletSite J h x f := by
  rw [dirichletSite_split hsym hdiag]
  unfold ip
  rw [sum_config_split_site x]
  have hterm : ∀ σ : Config V,
      gibbsProb J h (upd σ x true) * f (upd σ x true) *
          (f (upd σ x true) - K_site J h x f (upd σ x true)) +
      gibbsProb J h (upd σ x false) * f (upd σ x false) *
          (f (upd σ x false) - K_site J h x f (upd σ x false)) =
      (1 / 2 : ℝ) * ((gibbsProb J h (upd σ x true) + gibbsProb J h (upd σ x false)) /
          (2 * (Real.cosh (localField J h σ x)) ^ 2) *
        (f (upd σ x true) - f (upd σ x false)) ^ 2) := by
    intro σ
    rw [K_site_upd_self hdiag, K_site_upd_self hdiag]
    have hp := gibbsProb_pair_pPlus hsym hdiag h x σ
    have hm := gibbsProb_pair_pMinus hsym hdiag h x σ
    have hsum := pPlus_add_pMinus (localField J h σ x)
    have hprod := pPlus_mul_pMinus (localField J h σ x)
    set t := localField J h σ x
    set W := gibbsProb J h (upd σ x true) + gibbsProb J h (upd σ x false)
    set fp := f (upd σ x true)
    set fm := f (upd σ x false)
    have hK : K_site J h x f σ = pPlus t * fp + pMinus t * fm := rfl
    rw [hp, hm, hK]
    have h1 : W * pPlus t * fp * (fp - (pPlus t * fp + pMinus t * fm)) +
        W * pMinus t * fm * (fm - (pPlus t * fp + pMinus t * fm)) =
        W * (pPlus t * pMinus t) * (fp - fm) ^ 2 := by
      have h1a : fp - (pPlus t * fp + pMinus t * fm) = pMinus t * (fp - fm) := by
        linear_combination -fp * hsum
      have h1b : fm - (pPlus t * fp + pMinus t * fm) = -(pPlus t * (fp - fm)) := by
        linear_combination -fm * hsum
      rw [h1a, h1b]; ring
    rw [h1, hprod]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

lemma spin_monotone : Monotone spin := by
  intro a b hab
  cases a <;> cases b
  · simp [spin]
  · norm_num [spin]
  · exact absurd hab (by decide)
  · simp [spin]

lemma pPlus_monotone : Monotone pPlus := by
  intro t₁ t₂ hle
  unfold pPlus
  have hc1 := Real.cosh_pos t₁
  have hc2 := Real.cosh_pos t₂
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [Real.cosh_eq t₁, Real.cosh_eq t₂]
  have h1 : Real.exp t₁ * Real.exp (-t₂) ≤ Real.exp t₂ * Real.exp (-t₁) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

lemma K_site_monotone {J : V → V → ℝ} (hferro : ∀ x y, 0 ≤ J x y)
    (h : V → ℝ) (x : V) {f : Config V → ℝ} (hf : Monotone f) :
    Monotone (K_site J h x f) := by
  intro σ τ hst
  have hlf : localField J h σ x ≤ localField J h τ x := by
    unfold localField
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro y _
    exact mul_le_mul_of_nonneg_left (spin_monotone (hst y)) (hferro x y)
  have hpp : pPlus (localField J h σ x) ≤ pPlus (localField J h τ x) := pPlus_monotone hlf
  have hp_nn : 0 ≤ pPlus (localField J h σ x) := by unfold pPlus; positivity
  have hm_nn : 0 ≤ pMinus (localField J h τ x) := by unfold pMinus; positivity
  have hle_t : upd σ x true ≤ upd τ x true := fun y => by
    by_cases hy : y = x
    · subst hy; simp [upd]
    · simp [upd, hy, hst y]
  have hle_f : upd σ x false ≤ upd τ x false := fun y => by
    by_cases hy : y = x
    · subst hy; simp [upd]
    · simp [upd, hy, hst y]
  have hle_ft : upd σ x false ≤ upd τ x true := fun y => by
    by_cases hy : y = x
    · subst hy; simp [upd]
    · simp [upd, hy, hst y]
  have h1 : f (upd σ x true) ≤ f (upd τ x true) := hf hle_t
  have h2 : f (upd σ x false) ≤ f (upd τ x false) := hf hle_f
  have h3 : f (upd σ x false) ≤ f (upd τ x true) := hf hle_ft
  have hs1 := pPlus_add_pMinus (localField J h σ x)
  have hs2 := pPlus_add_pMinus (localField J h τ x)
  unfold K_site
  have hid :
      (pPlus (localField J h τ x) * f (upd τ x true) +
       pMinus (localField J h τ x) * f (upd τ x false)) -
      (pPlus (localField J h σ x) * f (upd σ x true) +
       pMinus (localField J h σ x) * f (upd σ x false)) =
      pPlus (localField J h σ x) * (f (upd τ x true) - f (upd σ x true)) +
      pMinus (localField J h τ x) * (f (upd τ x false) - f (upd σ x false)) +
      (pPlus (localField J h τ x) - pPlus (localField J h σ x)) *
        (f (upd τ x true) - f (upd σ x false)) := by
    have hm1 : pMinus (localField J h σ x) = 1 - pPlus (localField J h σ x) := by linarith
    have hm2 : pMinus (localField J h τ x) = 1 - pPlus (localField J h τ x) := by linarith
    rw [hm1, hm2]; ring
  nlinarith [mul_nonneg hp_nn (sub_nonneg.mpr h1),
             mul_nonneg hm_nn (sub_nonneg.mpr h2),
             mul_nonneg (sub_nonneg.mpr hpp) (sub_nonneg.mpr h3)]

/-! ### Lazy heat-bath operator `P_lazy` and Lemma 0 (monotone minimizer) -/

noncomputable def P_lazy (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) (σ : Config V) : ℝ :=
  (1 / 2 : ℝ) * f σ + (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, K_site J h x f σ

lemma P_lazy_expect [Nonempty V] {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x)
    (hdiag : ∀ x, J x x = 0) (h : V → ℝ) (f : Config V → ℝ) :
    expect J h (P_lazy J h f) = expect J h f := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold P_lazy expect
  have h1 : ∀ σ, gibbsProb J h σ * ((1 / 2 : ℝ) * f σ +
      (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, K_site J h x f σ) =
      (1 / 2 : ℝ) * (gibbsProb J h σ * f σ) +
      (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, gibbsProb J h σ * K_site J h x f σ := by
    intro σ
    rw [mul_add]
    congr 1
    · ring
    · rw [← mul_assoc, mul_comm (gibbsProb J h σ), mul_assoc, Finset.mul_sum]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have hK : ∑ x : V, ∑ σ : Config V, gibbsProb J h σ * K_site J h x f σ =
      (Fintype.card V : ℝ) * ∑ σ : Config V, gibbsProb J h σ * f σ := by
    have hstep : ∀ x : V, ∑ σ : Config V, gibbsProb J h σ * K_site J h x f σ =
        ∑ σ : Config V, gibbsProb J h σ * f σ := fun x => expect_K_site hsym hdiag h x f
    simp_rw [hstep, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hK]
  field_simp
  ring

lemma P_lazy_symm {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x) (hdiag : ∀ x, J x x = 0)
    (h : V → ℝ) (f g : Config V → ℝ) :
    ip J h f (P_lazy J h g) = ip J h (P_lazy J h f) g := by
  unfold ip P_lazy
  have hL : ∀ f' g' : Config V → ℝ,
      ∑ σ : Config V, gibbsProb J h σ * f' σ *
        ((1 / 2 : ℝ) * g' σ + (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, K_site J h x g' σ) =
      (1 / 2 : ℝ) * ip J h f' g' +
      (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, ip J h f' (K_site J h x g') := by
    intro f' g'
    have h1 : ∀ σ, gibbsProb J h σ * f' σ *
        ((1 / 2 : ℝ) * g' σ + (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, K_site J h x g' σ) =
        (1 / 2 : ℝ) * (gibbsProb J h σ * f' σ * g' σ) +
        (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, gibbsProb J h σ * f' σ * K_site J h x g' σ := by
      intro σ
      rw [mul_add]
      congr 1
      · ring
      · rw [← mul_assoc, mul_comm (gibbsProb J h σ * f' σ), mul_assoc, Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    rfl
  rw [hL f g]
  have hR : ∑ σ : Config V, gibbsProb J h σ *
      ((1 / 2 : ℝ) * f σ + (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, K_site J h x f σ) * g σ =
      ∑ σ : Config V, gibbsProb J h σ * g σ *
      ((1 / 2 : ℝ) * f σ + (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, K_site J h x f σ) := by
    apply Finset.sum_congr rfl; intro σ _; ring
  rw [hR, hL g f, ip_symm J h g f]
  congr 2
  apply Finset.sum_congr rfl
  intro x _
  rw [ip_K_site_symm hsym hdiag h x f g, ip_symm]

lemma ip_P_lazy_eq [Nonempty V] {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x)
    (hdiag : ∀ x, J x x = 0) (h : V → ℝ) (f : Config V → ℝ) :
    ip J h f (P_lazy J h f) =
      ip J h f f - dirichletForm J h f / (2 * (Fintype.card V : ℝ)) := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ip J h f (P_lazy J h f) =
      (1 / 2 : ℝ) * ip J h f f +
      (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, ip J h f (K_site J h x f) := by
    unfold ip P_lazy
    have h2 : ∀ σ, gibbsProb J h σ * f σ *
        ((1 / 2 : ℝ) * f σ + (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, K_site J h x f σ) =
        (1 / 2 : ℝ) * (gibbsProb J h σ * f σ * f σ) +
        (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, gibbsProb J h σ * f σ * K_site J h x f σ := by
      intro σ
      rw [mul_add]
      congr 1
      · ring
      · rw [← mul_assoc, mul_comm (gibbsProb J h σ * f σ), mul_assoc, Finset.mul_sum]
    simp_rw [h2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [h1]
  have hsum : ∑ x : V, ip J h f (K_site J h x f) =
      (Fintype.card V : ℝ) * ip J h f f - dirichletForm J h f := by
    unfold dirichletForm
    have hstep : ∀ x : V, ip J h f (K_site J h x f) = ip J h f f - dirichletSite J h x f := by
      intro x
      have hsub := ip_sub_K_site hsym hdiag h x f
      rw [ip_sub_right] at hsub
      linarith
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum]
  field_simp
  ring

lemma ip_P_lazy_ge_half [Nonempty V] {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x)
    (hdiag : ∀ x, J x x = 0) (h : V → ℝ) (f : Config V → ℝ) :
    (1 / 2 : ℝ) * ip J h f f ≤ ip J h f (P_lazy J h f) := by
  have hc : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : ip J h f (P_lazy J h f) =
      (1 / 2 : ℝ) * ip J h f f +
      (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, ip J h f (K_site J h x f) := by
    unfold ip P_lazy
    have h2 : ∀ σ, gibbsProb J h σ * f σ *
        ((1 / 2 : ℝ) * f σ + (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, K_site J h x f σ) =
        (1 / 2 : ℝ) * (gibbsProb J h σ * f σ * f σ) +
        (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, gibbsProb J h σ * f σ * K_site J h x f σ := by
      intro σ
      rw [mul_add]
      congr 1
      · ring
      · rw [← mul_assoc, mul_comm (gibbsProb J h σ * f σ), mul_assoc, Finset.mul_sum]
    simp_rw [h2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [h1]
  have hnn : 0 ≤ (1 / (2 * (Fintype.card V : ℝ))) * ∑ x : V, ip J h f (K_site J h x f) := by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun x _ => ip_K_site_nonneg hsym hdiag h x f
  linarith

lemma P_lazy_monotone {J : V → V → ℝ} (hferro : ∀ x y, 0 ≤ J x y)
    (h : V → ℝ) {f : Config V → ℝ} (hf : Monotone f) :
    Monotone (P_lazy J h f) := by
  intro σ τ hst
  unfold P_lazy
  have h1 : (1 / 2 : ℝ) * f σ ≤ (1 / 2 : ℝ) * f τ := mul_le_mul_of_nonneg_left (hf hst) (by norm_num)
  have h2 : ∑ x : V, K_site J h x f σ ≤ ∑ x : V, K_site J h x f τ :=
    Finset.sum_le_sum fun x _ => K_site_monotone hferro h x hf hst
  have hc : 0 ≤ 1 / (2 * (Fintype.card V : ℝ)) := by positivity
  linarith [mul_le_mul_of_nonneg_left h2 hc]

lemma P_lazy_add (J : V → V → ℝ) (h : V → ℝ) (f g : Config V → ℝ) :
    P_lazy J h (fun σ => f σ + g σ) = fun σ => P_lazy J h f σ + P_lazy J h g σ := by
  ext σ; unfold P_lazy K_site
  have h1 : ∀ x : V,
      pPlus (localField J h σ x) * (f (upd σ x true) + g (upd σ x true)) +
      pMinus (localField J h σ x) * (f (upd σ x false) + g (upd σ x false)) =
      (pPlus (localField J h σ x) * f (upd σ x true) + pMinus (localField J h σ x) * f (upd σ x false)) +
      (pPlus (localField J h σ x) * g (upd σ x true) + pMinus (localField J h σ x) * g (upd σ x false)) := by
    intro x; ring
  simp_rw [h1, Finset.sum_add_distrib]; ring

lemma P_lazy_smul (J : V → V → ℝ) (h : V → ℝ) (c : ℝ) (f : Config V → ℝ) :
    P_lazy J h (fun σ => c * f σ) = fun σ => c * P_lazy J h f σ := by
  ext σ; unfold P_lazy K_site
  have h1 : ∀ x : V,
      pPlus (localField J h σ x) * (c * f (upd σ x true)) +
      pMinus (localField J h σ x) * (c * f (upd σ x false)) =
      c * (pPlus (localField J h σ x) * f (upd σ x true) + pMinus (localField J h σ x) * f (upd σ x false)) := by
    intro x; ring
  simp_rw [h1, ← Finset.mul_sum]; ring

lemma P_lazy_psd_cauchy [Nonempty V] {J : V → V → ℝ} (hsym : ∀ x y, J x y = J y x)
    (hdiag : ∀ x, J x x = 0) (h : V → ℝ) (f g : Config V → ℝ) :
    (ip J h f (P_lazy J h g)) ^ 2 ≤ ip J h f (P_lazy J h f) * ip J h g (P_lazy J h g) := by
  have hnn : ∀ u, 0 ≤ ip J h u (P_lazy J h u) := fun u =>
    le_trans (mul_nonneg (by norm_num) (ip_self_nonneg J h u)) (ip_P_lazy_ge_half hsym hdiag h u)
  by_cases hg : ip J h g (P_lazy J h g) = 0
  · have hgi : ip J h g g = 0 := by
      have hge := ip_P_lazy_ge_half hsym hdiag h g
      have h0 := ip_self_nonneg J h g
      linarith
    have hfg := ip_cauchy_schwarz J h (P_lazy J h f) g
    rw [hgi, mul_zero] at hfg
    have hzero : ip J h (P_lazy J h f) g = 0 := sq_eq_zero_iff.mp (le_antisymm hfg (sq_nonneg _))
    rw [P_lazy_symm hsym hdiag, hzero, hg]; norm_num
  · have hgpos : 0 < ip J h g (P_lazy J h g) := lt_of_le_of_ne (hnn g) (Ne.symm hg)
    set t := -(ip J h f (P_lazy J h g) / ip J h g (P_lazy J h g))
    have hq := hnn (fun σ => f σ + t * g σ)
    rw [P_lazy_add, P_lazy_smul, ip_add_left, ip_add_right, ip_add_right,
        ip_smul_left, ip_smul_right, ip_smul_left, ip_smul_right,
        P_lazy_symm hsym hdiag h g f, ip_symm J h (P_lazy J h g) f] at hq
    have hsimp : ip J h f (P_lazy J h f) + t * ip J h f (P_lazy J h g) +
        (t * ip J h f (P_lazy J h g) + t * (t * ip J h g (P_lazy J h g))) =
        ip J h f (P_lazy J h f) - (ip J h f (P_lazy J h g)) ^ 2 / ip J h g (P_lazy J h g) := by
      dsimp only [t]; field_simp; ring
    rw [hsimp] at hq
    exact (div_le_iff₀ hgpos).mp (by linarith)

/-- Every function on `Config V` is a difference of two monotone functions. -/
lemma eq_sub_monotone (g : Config V → ℝ) :
    ∃ g₁ g₂ : Config V → ℝ, Monotone g₁ ∧ Monotone g₂ ∧ g = fun σ => g₁ σ - g₂ σ := by
  let ham : Config V → ℝ := fun σ => ∑ x : V, if σ x then (1 : ℝ) else 0
  let M : ℝ := 1 + ∑ σ : Config V, |g σ|
  have hM : 0 ≤ M := by
    dsimp only [M]
    have hnn : 0 ≤ ∑ σ : Config V, |g σ| := Finset.sum_nonneg fun σ _ => abs_nonneg _
    linarith
  have hham_step : ∀ {σ τ : Config V}, σ ≤ τ → σ ≠ τ → ham σ + 1 ≤ ham τ := by
    intro σ τ hst hne
    have hex : ∃ x : V, σ x = false ∧ τ x = true := by
      by_contra hall
      push Not at hall
      apply hne; ext x
      cases h1 : σ x <;> cases h2 : τ x
      · rfl
      · exact absurd h2 (hall x h1)
      · have hle := hst x; rw [h1, h2] at hle
        exact absurd hle (show ¬((true : Bool) ≤ false) by decide)
      · rfl
    obtain ⟨x₀, hx1, hx2⟩ := hex
    dsimp only [ham]
    have hdiff : (∑ x : V, if τ x then (1 : ℝ) else 0) -
        (∑ x : V, if σ x then (1 : ℝ) else 0) =
        ∑ x : V, ((if τ x then (1 : ℝ) else 0) - (if σ x then (1 : ℝ) else 0)) := by
      rw [Finset.sum_sub_distrib]
    have hge1 : 1 ≤ ∑ x : V, ((if τ x then (1 : ℝ) else 0) - (if σ x then (1 : ℝ) else 0)) := by
      have hterm_nn : ∀ x ∈ (Finset.univ : Finset V),
          0 ≤ (if τ x then (1 : ℝ) else 0) - (if σ x then (1 : ℝ) else 0) := by
        intro x _
        have hle := hst x
        cases h1 : σ x <;> cases h2 : τ x
        · simp
        · norm_num
        · rw [h1, h2] at hle
          exact absurd hle (show ¬((true : Bool) ≤ false) by decide)
        · simp
      have hsingle := Finset.single_le_sum hterm_nn (Finset.mem_univ x₀)
      simpa [hx1, hx2] using hsingle
    linarith
  refine ⟨fun σ => g σ + M * ham σ, fun σ => M * ham σ, ?_, ?_, ?_⟩
  · intro σ τ hst
    by_cases heq : σ = τ
    · subst heq; exact le_refl _
    · have h1 := hham_step hst heq
      have hσ : |g σ| ≤ ∑ ρ : Config V, |g ρ| :=
        Finset.single_le_sum (fun ρ _ => abs_nonneg (g ρ)) (Finset.mem_univ σ)
      have hτ : |g τ| ≤ ∑ ρ : Config V, |g ρ| :=
        Finset.single_le_sum (fun ρ _ => abs_nonneg (g ρ)) (Finset.mem_univ τ)
      have hbound : g σ - g τ ≤ 2 * (∑ ρ : Config V, |g ρ|) := by
        linarith [le_abs_self (g σ), neg_le_abs (g τ)]
      -- Wait: use 2 * M? Actually M = 1 + 2 * ∑ |g| is even safer! Let's check:
      -- No, |g σ| + |g τ| ≤ ∑ |g ρ| because σ ≠ τ!
      have hpair : |g σ| + |g τ| ≤ ∑ ρ : Config V, |g ρ| := by
        have hsub : ({σ, τ} : Finset (Config V)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ _ _ => abs_nonneg (g ρ))
        rw [Finset.sum_pair heq] at hle
        exact hle
      have hdiff : g σ - g τ ≤ M := by
        dsimp only [M]; linarith [le_abs_self (g σ), neg_le_abs (g τ)]
      nlinarith
  · intro σ τ hst
    by_cases heq : σ = τ
    · subst heq; exact le_refl _
    · nlinarith [hham_step hst heq]
  · ext σ; ring

lemma isCompact_unitSphere (J : V → V → ℝ) (h : V → ℝ) :
    IsCompact { f : Config V → ℝ | expect J h f = 0 ∧ ip J h f f = 1 } := by
  let B : Config V → ℝ := fun σ => (gibbsProb J h σ)⁻¹ + 1
  have hsub : { f : Config V → ℝ | expect J h f = 0 ∧ ip J h f f = 1 } ⊆ Set.Icc (-B) B := by
    intro f ⟨_, h1⟩
    constructor <;> intro σ
    · have hle : gibbsProb J h σ * (f σ) ^ 2 ≤ 1 := by
        have hterm : gibbsProb J h σ * (f σ) ^ 2 ≤ ∑ τ : Config V, gibbsProb J h τ * (f τ) ^ 2 :=
          Finset.single_le_sum (fun τ _ => mul_nonneg (gibbsProb_pos J h τ).le (sq_nonneg _))
            (Finset.mem_univ σ)
        have heq : ∑ τ : Config V, gibbsProb J h τ * (f τ) ^ 2 = ip J h f f := by
          unfold ip; apply Finset.sum_congr rfl; intro τ _; ring
        linarith
      have hsq : (f σ) ^ 2 ≤ (gibbsProb J h σ)⁻¹ := by
        have hp := gibbsProb_pos J h σ
        rw [← one_div, le_div_iff₀ hp]
        linarith
      dsimp only [Pi.neg_apply, B]
      nlinarith [sq_nonneg (f σ + 1)]
    · have hle : gibbsProb J h σ * (f σ) ^ 2 ≤ 1 := by
        have hterm : gibbsProb J h σ * (f σ) ^ 2 ≤ ∑ τ : Config V, gibbsProb J h τ * (f τ) ^ 2 :=
          Finset.single_le_sum (fun τ _ => mul_nonneg (gibbsProb_pos J h τ).le (sq_nonneg _))
            (Finset.mem_univ σ)
        have heq : ∑ τ : Config V, gibbsProb J h τ * (f τ) ^ 2 = ip J h f f := by
          unfold ip; apply Finset.sum_congr rfl; intro τ _; ring
        linarith
      have hsq : (f σ) ^ 2 ≤ (gibbsProb J h σ)⁻¹ := by
        have hp := gibbsProb_pos J h σ
        rw [← one_div, le_div_iff₀ hp]
        linarith
      dsimp only [B]
      nlinarith [sq_nonneg (f σ - 1)]
  have hcl : IsClosed { f : Config V → ℝ | expect J h f = 0 ∧ ip J h f f = 1 } := by
    have hc1 : Continuous (fun f : Config V → ℝ => expect J h f) := by
      unfold expect
      exact continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_apply σ)
    have hc2 : Continuous (fun f : Config V → ℝ => ip J h f f) := by
      unfold ip
      exact continuous_finsetSum _ fun σ _ =>
        (continuous_const.mul (continuous_apply σ)).mul (continuous_apply σ)
    exact (isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)
  exact isCompact_Icc.of_isClosed_subset hcl hsub

lemma continuous_dirichletForm (J : V → V → ℝ) (h : V → ℝ) :
    Continuous (fun f : Config V → ℝ => dirichletForm J h f) := by
  unfold dirichletForm dirichletSite
  exact continuous_finsetSum _ fun x _ =>
    continuous_const.mul (continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (((continuous_apply σ).sub (continuous_apply (flip σ x))).pow 2))

omit [DecidableEq V] [Fintype V] in
lemma isClosed_monotone : IsClosed { f : Config V → ℝ | Monotone f } := by
  have heq : { f : Config V → ℝ | Monotone f } =
      ⋂ p : { p : Config V × Config V // p.1 ≤ p.2 }, { f : Config V → ℝ | f p.1.1 ≤ f p.1.2 } := by
    ext f; simp [Monotone]
  rw [heq]
  exact isClosed_iInter fun p => isClosed_le (continuous_apply p.1.1) (continuous_apply p.1.2)

/-- **Lemma 0**: For any ferromagnetic Ising model (`J ≥ 0`, symmetric, zero diagonal) on a
nonempty finite vertex set `V`, the spectral gap is attained by a monotone function of unit
variance. -/
theorem exists_monotone_minimizer [Nonempty V] {J : V → V → ℝ}
    (hsym : ∀ x y, J x y = J y x) (hdiag : ∀ x, J x x = 0) (hferro : ∀ x y, 0 ≤ J x y)
    (h : V → ℝ) :
    ∃ f : Config V → ℝ, Monotone f ∧ variance J h f = 1 ∧ dirichletForm J h f = spectralGap J h := by
  let S : Set (Config V → ℝ) := { f | expect J h f = 0 ∧ ip J h f f = 1 }
  have hScomp : IsCompact S := isCompact_unitSphere J h
  have hSne : S.Nonempty := by
    obtain ⟨f, h1, h2⟩ := exists_unit_zero_mean J h
    exact ⟨f, h1, h2⟩
  -- Step 1: attain the minimum on S at some g₀ ∈ S
  obtain ⟨g₀, hg₀S, hg₀min⟩ := hScomp.exists_isMinOn hSne (continuous_dirichletForm J h).continuousOn
  have hg₀_gap : dirichletForm J h g₀ = spectralGap J h := by
    apply le_antisymm
    · apply le_csInf
      · exact ⟨dirichletForm J h g₀, g₀, by rw [variance_eq_ip_of_expect_zero J h hg₀S.1]; exact hg₀S.2, rfl⟩
      · rintro r ⟨f, hvf, rfl⟩
        set f' : Config V → ℝ := fun σ => f σ - expect J h f
        have hf'S : f' ∈ S := by
          refine ⟨?_, ?_⟩
          · dsimp only [f']; rw [expect_sub_const]; ring
          · rw [← variance_eq_ip_of_expect_zero J h (by dsimp only [f']; rw [expect_sub_const]; ring)]
            dsimp only [f']; rw [variance_sub_const, hvf]
        have hle : dirichletForm J h g₀ ≤ dirichletForm J h f' := hg₀min hf'S
        dsimp only [f'] at hle
        rwa [dirichletForm_sub_const] at hle
    · exact spectralGap_le_dirichletForm J h
        (by rw [variance_eq_ip_of_expect_zero J h hg₀S.1]; exact hg₀S.2)
  -- Step 2: first-order optimality implies P_lazy g₀ = μ • g₀
  set μ : ℝ := 1 - spectralGap J h / (2 * (Fintype.card V : ℝ))
  have hμ_ge : (1 / 2 : ℝ) ≤ μ := by
    have h1 := ip_P_lazy_ge_half hsym hdiag h g₀
    rw [ip_P_lazy_eq hsym hdiag, hg₀S.2, hg₀_gap] at h1
    linarith
  have hμ_pos : 0 < μ := by linarith
  have hP_le : ∀ w : Config V → ℝ, expect J h w = 0 → ip J h w (P_lazy J h w) ≤ μ * ip J h w w := by
    intro w hw
    rw [ip_P_lazy_eq hsym hdiag]
    have hgap := spectralGap_mul_ip_le J h hw
    have hc : (0 : ℝ) < 2 * (Fintype.card V : ℝ) := by positivity
    have hdiv : spectralGap J h * ip J h w w / (2 * (Fintype.card V : ℝ)) ≤
        dirichletForm J h w / (2 * (Fintype.card V : ℝ)) :=
      div_le_div_of_nonneg_right hgap hc.le
    dsimp only [μ]
    rw [sub_mul, one_mul, div_mul_eq_mul_div]
    linarith
  have hPg₀_ip : ip J h g₀ (P_lazy J h g₀) = μ := by
    rw [ip_P_lazy_eq hsym hdiag, hg₀S.2, hg₀_gap]
  have hPg₀_eig : P_lazy J h g₀ = fun σ => μ * g₀ σ := by
    set r : Config V → ℝ := fun σ => P_lazy J h g₀ σ - μ * g₀ σ
    have hre : expect J h r = 0 := by
      dsimp only [r]
      have h1 : expect J h (fun σ => P_lazy J h g₀ σ + (-μ) * g₀ σ) =
          expect J h (P_lazy J h g₀) + (-μ) * expect J h g₀ := by
        rw [expect_add, expect_smul]
      have h2 : (fun σ => P_lazy J h g₀ σ - μ * g₀ σ) = fun σ => P_lazy J h g₀ σ + (-μ) * g₀ σ := by
        ext σ; ring
      rw [h2, h1, P_lazy_expect hsym hdiag, hg₀S.1]; ring
    have hrg₀ : ip J h g₀ r = 0 := by
      dsimp only [r]
      rw [ip_sub_right, ip_smul_right, hPg₀_ip, hg₀S.2]; ring
    have hrr : ip J h r r = 0 := by
      by_contra hne
      have hrpos : 0 < ip J h r r := lt_of_le_of_ne (ip_self_nonneg J h r) (Ne.symm hne)
      -- For all t ∈ ℝ, let w = g₀ + t r; expect w = 0, so ip w (P w) ≤ μ ip w w
      -- Expanding: 2 t ip r r + t^2 (ip r (P r) - μ ip r r) ≤ 0 for all t, impossible since ip r r > 0!
      have hquad : ∀ t : ℝ, 2 * t * ip J h r r + t ^ 2 * (ip J h r (P_lazy J h r) - μ * ip J h r r) ≤ 0 := by
        intro t
        set w : Config V → ℝ := fun σ => g₀ σ + t * r σ
        have hwe : expect J h w = 0 := by
          dsimp only [w]; rw [expect_add, expect_smul, hg₀S.1, hre]; ring
        have hle := hP_le w hwe
        dsimp only [w] at hle
        rw [P_lazy_add, P_lazy_smul, ip_add_left, ip_add_right, ip_add_right,
            ip_smul_left, ip_smul_right, ip_smul_left, ip_smul_right,
            P_lazy_symm hsym hdiag h g₀ r, ip_symm J h (P_lazy J h g₀) r,
            ip_add_left, ip_add_right, ip_add_right,
            ip_smul_left, ip_smul_right, ip_smul_left, ip_smul_right,
            ip_symm J h r g₀] at hle
        have hrPg₀ : ip J h r (P_lazy J h g₀) = ip J h r r := by
          have h1 : ip J h r r = ip J h r (P_lazy J h g₀) - μ * ip J h r g₀ := by
            dsimp only [r]; rw [ip_sub_right, ip_smul_right]
          rw [ip_symm J h r g₀, hrg₀] at h1
          linarith
        rw [hPg₀_ip, hg₀S.2, hrg₀, hrPg₀] at hle
        linarith
      -- Pick small positive t so linear term beats quadratic term
      set B := |ip J h r (P_lazy J h r) - μ * ip J h r r| + 1
      have hB : 0 < B := by positivity
      set t := ip J h r r / B
      have ht : 0 < t := div_pos hrpos hB
      have hq := hquad t
      have h1 : t * |ip J h r (P_lazy J h r) - μ * ip J h r r| ≤ ip J h r r := by
        have hle : |ip J h r (P_lazy J h r) - μ * ip J h r r| ≤ B := by dsimp only [B]; linarith
        calc t * |ip J h r (P_lazy J h r) - μ * ip J h r r| ≤ t * B :=
              mul_le_mul_of_nonneg_left hle ht.le
          _ = ip J h r r := div_mul_cancel₀ _ hB.ne'
      have h2 : t ^ 2 * (ip J h r (P_lazy J h r) - μ * ip J h r r) ≥ -(t * ip J h r r) := by
        have habs : -( |ip J h r (P_lazy J h r) - μ * ip J h r r| ) ≤
            ip J h r (P_lazy J h r) - μ * ip J h r r := neg_abs_le _
        nlinarith [mul_le_mul_of_nonneg_left habs (sq_nonneg t)]
      nlinarith
    ext σ
    have hsum : ∑ τ : Config V, gibbsProb J h τ * (r τ) ^ 2 = 0 := by
      convert hrr using 1; unfold ip; apply Finset.sum_congr rfl; intro τ _; ring
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ =>
      mul_nonneg (gibbsProb_pos J h τ).le (sq_nonneg _))).mp hsum σ (Finset.mem_univ σ)
    have hr0 : r σ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (gibbsProb_pos J h σ).ne')
    dsimp only [r] at hr0; linarith
  -- Step 3: decompose g₀ = g₁ - g₂ with g₁, g₂ monotone; find monotone f₀ with expect = 0 and ⟨g₀, f₀⟩ ≠ 0
  obtain ⟨g₁, g₂, hg₁, hg₂, hsub⟩ := eq_sub_monotone g₀
  have hex_f0 : ∃ f₀ : Config V → ℝ, Monotone f₀ ∧ expect J h f₀ = 0 ∧ ip J h g₀ f₀ ≠ 0 := by
    have h1 : ip J h g₀ g₁ - ip J h g₀ g₂ = 1 := by
      rw [← ip_sub_right]
      have heq : (fun σ => g₁ σ - g₂ σ) = g₀ := hsub.symm
      rw [heq, hg₀S.2]
    have hne : ip J h g₀ g₁ ≠ 0 ∨ ip J h g₀ g₂ ≠ 0 := by
      by_contra hboth; push Not at hboth; linarith
    rcases hne with hne1 | hne2
    · refine ⟨fun σ => g₁ σ - expect J h g₁, fun σ τ hst => by linarith [hg₁ hst],
              by rw [expect_sub_const]; ring, ?_⟩
      rw [ip_sub_right]
      have hc : ip J h g₀ (fun _ => expect J h g₁) = 0 := by
        unfold ip; simp_rw [← Finset.sum_mul]; rw [show ∑ σ, gibbsProb J h σ * g₀ σ = expect J h g₀ from rfl, hg₀S.1, zero_mul]
      rw [hc, sub_zero]; exact hne1
    · refine ⟨fun σ => g₂ σ - expect J h g₂, fun σ τ hst => by linarith [hg₂ hst],
              by rw [expect_sub_const]; ring, ?_⟩
      rw [ip_sub_right]
      have hc : ip J h g₀ (fun _ => expect J h g₂) = 0 := by
        unfold ip; simp_rw [← Finset.sum_mul]; rw [show ∑ σ, gibbsProb J h σ * g₀ σ = expect J h g₀ from rfl, hg₀S.1, zero_mul]
      rw [hc, sub_zero]; exact hne2
  obtain ⟨f₀, hf₀_mono, hf₀_exp, hf₀_ip⟩ := hex_f0
  -- Step 4: iterate P_lazy^n f₀; compare with maximum m of ⟨u, P u⟩ on K = S ∩ Monotone
  let K : Set (Config V → ℝ) := S ∩ { f | Monotone f }
  have hKcomp : IsCompact K := hScomp.inter_right isClosed_monotone
  have hf₀_norm_pos : 0 < ip J h f₀ f₀ := by
    have hcs := ip_cauchy_schwarz J h g₀ f₀
    rw [hg₀S.2, one_mul] at hcs
    have hsq : 0 < (ip J h g₀ f₀) ^ 2 := sq_pos_of_ne_zero hf₀_ip
    linarith
  have hKne : K.Nonempty := by
    set s := Real.sqrt (ip J h f₀ f₀)
    have hs : 0 < s := Real.sqrt_pos.mpr hf₀_norm_pos
    refine ⟨fun σ => (1 / s) * f₀ σ, ⟨?_, ?_⟩, ?_⟩
    · rw [expect_smul, hf₀_exp, mul_zero]
    · rw [ip_smul_left, ip_smul_right]
      have hsq : s * s = ip J h f₀ f₀ := Real.mul_self_sqrt hf₀_norm_pos.le
      have hne : s ≠ 0 := hs.ne'
      field_simp; linarith
    · intro σ τ hst; exact mul_le_mul_of_nonneg_left (hf₀_mono hst) (by positivity)
  have hcont_P : Continuous (fun f : Config V → ℝ => ip J h f (P_lazy J h f)) := by
    have heq : (fun f : Config V → ℝ => ip J h f (P_lazy J h f)) =
        (fun f : Config V → ℝ => ip J h f f - dirichletForm J h f / (2 * (Fintype.card V : ℝ))) :=
      funext fun f => ip_P_lazy_eq hsym hdiag h f
    rw [heq]
    have hc1 : Continuous (fun f : Config V → ℝ => ip J h f f) := by
      unfold ip
      exact continuous_finsetSum _ fun σ _ =>
        (continuous_const.mul (continuous_apply σ)).mul (continuous_apply σ)
    exact hc1.sub ((continuous_dirichletForm J h).div_const _)
  obtain ⟨uStar, huStarK, huStarMax⟩ := hKcomp.exists_isMaxOn hKne hcont_P.continuousOn
  set m := ip J h uStar (P_lazy J h uStar)
  have hm_le : m ≤ μ := by
    have hle := hP_le uStar huStarK.1.1
    rw [huStarK.1.2, mul_one] at hle
    exact hle
  have hm_eq : m = μ := by
    by_contra hne
    have hm_lt : m < μ := lt_of_le_of_ne hm_le hne
    have hm_nn : 0 ≤ m := by
      have h1 := ip_P_lazy_ge_half hsym hdiag h uStar
      rw [huStarK.1.2] at h1; linarith
    let iter : ℕ → Config V → ℝ := fun n => (P_lazy J h)^[n] f₀
    have hiter_mono : ∀ n, Monotone (iter n) := by
      intro n; induction n with
      | zero => exact hf₀_mono
      | succ n ih => simpa [iter, Function.iterate_succ_apply'] using P_lazy_monotone hferro h ih
    have hiter_exp : ∀ n, expect J h (iter n) = 0 := by
      intro n; induction n with
      | zero => exact hf₀_exp
      | succ n ih =>
        dsimp only [iter]; rw [Function.iterate_succ_apply', P_lazy_expect hsym hdiag]; exact ih
    have hiter_eig : ∀ n, ip J h g₀ (iter n) = μ ^ n * ip J h g₀ f₀ := by
      intro n; induction n with
      | zero => simp [iter]
      | succ n ih =>
        dsimp only [iter]
        rw [Function.iterate_succ_apply', P_lazy_symm hsym hdiag, hPg₀_eig, ip_smul_left, ih]
        ring
    have hiter_lower : ∀ n, μ ^ (2 * n) * (ip J h g₀ f₀) ^ 2 ≤ ip J h (iter n) (iter n) := by
      intro n
      have hcs := ip_cauchy_schwarz J h g₀ (iter n)
      rw [hg₀S.2, one_mul, hiter_eig n] at hcs
      have heq : (μ ^ n * ip J h g₀ f₀) ^ 2 = μ ^ (2 * n) * (ip J h g₀ f₀) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm n 2]
      linarith
    have hiter_step : ∀ n, ip J h (iter (n + 1)) (iter (n + 1)) ≤
        μ * m * ip J h (iter n) (iter n) := by
      intro n
      set w := iter n
      have hw_next : iter (n + 1) = P_lazy J h w := Function.iterate_succ_apply' (P_lazy J h) n f₀
      rw [hw_next]
      have hPw_exp : expect J h (P_lazy J h w) = 0 := by
        rw [P_lazy_expect hsym hdiag]; exact hiter_exp n
      have hpsd := P_lazy_psd_cauchy hsym hdiag h (P_lazy J h w) w
      have hbd1 := hP_le (P_lazy J h w) hPw_exp
      have hnorm_le : ip J h (P_lazy J h w) (P_lazy J h w) ≤ μ * ip J h w (P_lazy J h w) := by
        by_cases h0 : ip J h (P_lazy J h w) (P_lazy J h w) = 0
        · rw [h0]
          have hnn := ip_P_lazy_ge_half hsym hdiag h w
          have hnn2 := ip_self_nonneg J h w
          nlinarith
        · have hpos : 0 < ip J h (P_lazy J h w) (P_lazy J h w) :=
            lt_of_le_of_ne (ip_self_nonneg J h _) (Ne.symm h0)
          have h1 : (ip J h (P_lazy J h w) (P_lazy J h w)) ^ 2 ≤
              (μ * ip J h (P_lazy J h w) (P_lazy J h w)) * ip J h w (P_lazy J h w) := by
            have hsym_pw : ip J h (P_lazy J h w) (P_lazy J h w) =
                ip J h (P_lazy J h w) (P_lazy J h w) := rfl
            -- wait: hpsd has ip (P w) (P w)^2 ≤ ip (P w) (P (P w)) * ip w (P w)
            calc (ip J h (P_lazy J h w) (P_lazy J h w)) ^ 2
                ≤ ip J h (P_lazy J h w) (P_lazy J h (P_lazy J h w)) * ip J h w (P_lazy J h w) := hpsd
              _ ≤ (μ * ip J h (P_lazy J h w) (P_lazy J h w)) * ip J h w (P_lazy J h w) := by
                have hwnn : 0 ≤ ip J h w (P_lazy J h w) :=
                  le_trans (mul_nonneg (by norm_num) (ip_self_nonneg J h w))
                    (ip_P_lazy_ge_half hsym hdiag h w)
                exact mul_le_mul_of_nonneg_right hbd1 hwnn
          nlinarith
      have hwnorm_pos : 0 < ip J h w w := by
        have hlow := hiter_lower n
        have hpos1 : 0 < μ ^ (2 * n) * (ip J h g₀ f₀) ^ 2 :=
          mul_pos (pow_pos hμ_pos _) (sq_pos_of_ne_zero hf₀_ip)
        linarith
      have hw_ray : ip J h w (P_lazy J h w) ≤ m * ip J h w w := by
        set s := Real.sqrt (ip J h w w)
        have hs : 0 < s := Real.sqrt_pos.mpr hwnorm_pos
        set u : Config V → ℝ := fun σ => (1 / s) * w σ
        have huK : u ∈ K := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · dsimp only [u]; rw [expect_smul, hiter_exp n, mul_zero]
          · dsimp only [u]; rw [ip_smul_left, ip_smul_right]
            have hsq : s * s = ip J h w w := Real.mul_self_sqrt hwnorm_pos.le
            have hne : s ≠ 0 := hs.ne'
            field_simp; linarith
          · intro σ τ hst; exact mul_le_mul_of_nonneg_left (hiter_mono n hst) (by positivity)
        have hle : ip J h u (P_lazy J h u) ≤ m := huStarMax huK
        dsimp only [u] at hle
        rw [P_lazy_smul, ip_smul_left, ip_smul_right] at hle
        have hsq : s * s = ip J h w w := Real.mul_self_sqrt hwnorm_pos.le
        have hne : s ≠ 0 := hs.ne'
        have heq : 1 / s * (1 / s * ip J h w (P_lazy J h w)) = ip J h w (P_lazy J h w) / ip J h w w := by
          field_simp; rw [← hsq]; ring
        rw [heq] at hle
        exact (div_le_iff₀ hwnorm_pos).mp hle
      nlinarith
    have hiter_upper : ∀ n, ip J h (iter n) (iter n) ≤ (μ * m) ^ n * ip J h f₀ f₀ := by
      intro n; induction n with
      | zero => simp [iter]
      | succ n ih =>
        have hstep := hiter_step n
        have hμm : 0 ≤ μ * m := mul_nonneg hμ_pos.le hm_nn
        calc ip J h (iter (n + 1)) (iter (n + 1))
            ≤ μ * m * ip J h (iter n) (iter n) := hstep
          _ ≤ μ * m * ((μ * m) ^ n * ip J h f₀ f₀) := mul_le_mul_of_nonneg_left ih hμm
          _ = (μ * m) ^ (n + 1) * ip J h f₀ f₀ := by rw [pow_succ']; ring
    -- Contradiction: (m / μ)^n * ip f₀ f₀ ≥ (ip g₀ f₀)^2 > 0 for all n, impossible since m / μ < 1!
    have hratio_lt : m / μ < 1 := (div_lt_one hμ_pos).mpr hm_lt
    have hratio_nn : 0 ≤ m / μ := div_nonneg hm_nn hμ_pos.le
    have htend : Filter.Tendsto (fun n : ℕ => (m / μ) ^ n * ip J h f₀ f₀) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).mul_const (ip J h f₀ f₀)
    have hpos_c : 0 < (ip J h g₀ f₀) ^ 2 := sq_pos_of_ne_zero hf₀_ip
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ((ip J h g₀ f₀) ^ 2) hpos_c
    have hN' := hN N (le_refl N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hratio_nn N) hf₀_norm_pos.le)] at hN'
    have hlow := hiter_lower N
    have hup := hiter_upper N
    have hcomb : μ ^ (2 * N) * (ip J h g₀ f₀) ^ 2 ≤ (μ * m) ^ N * ip J h f₀ f₀ := le_trans hlow hup
    have hdiv : (ip J h g₀ f₀) ^ 2 ≤ (m / μ) ^ N * ip J h f₀ f₀ := by
      have hμ2 : 0 < μ ^ (2 * N) := pow_pos hμ_pos _
      have h1 : (μ * m) ^ N / μ ^ (2 * N) = (m / μ) ^ N := by
        rw [mul_pow, div_pow, show 2 * N = N + N from two_mul N, pow_add]
        have hμN : μ ^ N ≠ 0 := (pow_pos hμ_pos N).ne'
        field_simp
      have h2 := div_le_div_of_nonneg_right hcomb hμ2.le
      rw [mul_div_cancel_left₀ _ hμ2.ne', mul_div_right_comm, h1] at h2
      exact h2
    linarith
  -- Step 5: uStar ∈ K achieves m = μ, hence dirichletForm uStar = spectralGap
  refine ⟨uStar, huStarK.2, ?_, ?_⟩
  · rw [variance_eq_ip_of_expect_zero J h huStarK.1.1, huStarK.1.2]
  · have h1 := ip_P_lazy_eq hsym hdiag h uStar
    rw [huStarK.1.2] at h1
    have h2 : 1 - dirichletForm J h uStar / (2 * (Fintype.card V : ℝ)) =
        1 - spectralGap J h / (2 * (Fintype.card V : ℝ)) := by
      linarith [h1, hm_eq]
    have hc : (2 * (Fintype.card V : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      linarith
    have h3 : dirichletForm J h uStar / (2 * (Fintype.card V : ℝ)) =
        spectralGap J h / (2 * (Fintype.card V : ℝ)) := by linarith
    exact (div_left_inj' hc).mp h3

/-! ### Continuity of `spectralGap` in the leaf coupling and barrier monotonicity -/

lemma continuous_gibbsProb_J_with (J : V → V → ℝ) (h : V → ℝ) (u v : V) (σ : Config V) :
    Continuous (fun t : ℝ => gibbsProb (J_with J u v t) h σ) := by
  have hham : ∀ τ : Config V, Continuous (fun t : ℝ => hamiltonian (J_with J u v t) h τ) := by
    intro τ
    unfold hamiltonian J_with
    refine continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun x _ =>
      continuous_finsetSum _ fun y _ => ?_))
    by_cases hxy : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · simp only [if_pos hxy]
      exact (continuous_id.mul continuous_const).mul continuous_const
    · simp only [if_neg hxy]
      exact continuous_const
  have hw : ∀ τ : Config V, Continuous (fun t : ℝ => gibbsWeight (J_with J u v t) h τ) :=
    fun τ => Real.continuous_exp.comp (hham τ)
  have hZ : Continuous (fun t : ℝ => Z (J_with J u v t) h) :=
    continuous_finsetSum _ fun τ _ => hw τ
  unfold gibbsProb
  exact (hw σ).div hZ fun t => (Z_pos _ _).ne'

lemma continuous_flipRate_J_with (J : V → V → ℝ) (h : V → ℝ) (u v x : V) (σ : Config V) :
    Continuous (fun t : ℝ => flipRate (J_with J u v t) h x σ) := by
  have hlf : Continuous (fun t : ℝ => localField (J_with J u v t) h σ x) := by
    unfold localField J_with
    refine continuous_const.add (continuous_finsetSum _ fun y _ => ?_)
    by_cases hxy : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · simp only [if_pos hxy]
      exact continuous_id.mul continuous_const
    · simp only [if_neg hxy]
      exact continuous_const
  unfold flipRate pPlus pMinus
  split_ifs
  · exact (Real.continuous_exp.comp hlf.neg).div
      (continuous_const.mul (Real.continuous_cosh.comp hlf))
      fun t => by positivity
  · exact (Real.continuous_exp.comp hlf).div
      (continuous_const.mul (Real.continuous_cosh.comp hlf))
      fun t => by positivity

lemma continuous_spectralGap_J_with [Nonempty V] (J : V → V → ℝ) (h : V → ℝ) (u v : V) :
    Continuous (fun t : ℝ => spectralGap (J_with J u v t) h) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  -- Step 1: get a minimizer f₀ at t₀ for upper semicontinuity
  let S0 : Set (Config V → ℝ) :=
    { f | expect (J_with J u v t₀) h f = 0 ∧ ip (J_with J u v t₀) h f f = 1 }
  obtain ⟨f₀, hf₀S, hf₀min⟩ := (isCompact_unitSphere (J_with J u v t₀) h).exists_isMinOn
    (by obtain ⟨f, h1, h2⟩ := exists_unit_zero_mean (J_with J u v t₀) h; exact ⟨f, h1, h2⟩)
    (continuous_dirichletForm (J_with J u v t₀) h).continuousOn
  have hf₀_gap : dirichletForm (J_with J u v t₀) h f₀ = spectralGap (J_with J u v t₀) h := by
    apply le_antisymm
    · apply le_csInf
      · exact ⟨dirichletForm (J_with J u v t₀) h f₀, f₀,
          by rw [variance_eq_ip_of_expect_zero _ _ hf₀S.1]; exact hf₀S.2, rfl⟩
      · rintro r ⟨f, hvf, rfl⟩
        set f' : Config V → ℝ := fun σ => f σ - expect (J_with J u v t₀) h f
        have hf'S : f' ∈ S0 := ⟨by dsimp only [f']; rw [expect_sub_const]; ring,
          by rw [← variance_eq_ip_of_expect_zero _ _ (by dsimp only [f']; rw [expect_sub_const]; ring)]
             dsimp only [f']; rw [variance_sub_const, hvf]⟩
        simpa [f', dirichletForm_sub_const] using hf₀min hf'S
    · exact spectralGap_le_dirichletForm _ _
        (by rw [variance_eq_ip_of_expect_zero _ _ hf₀S.1]; exact hf₀S.2)
  -- Continuity of t ↦ dirichletForm t f₀ / variance t f₀ at t₀
  have hcont_E0 : Continuous (fun t : ℝ => dirichletForm (J_with J u v t) h f₀) := by
    unfold dirichletForm dirichletSite
    exact continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_finsetSum _ fun σ _ =>
      ((continuous_gibbsProb_J_with J h u v σ).mul
       (continuous_flipRate_J_with J h u v x σ)).mul continuous_const)
  have hcont_V0 : Continuous (fun t : ℝ => variance (J_with J u v t) h f₀) := by
    unfold variance expect
    exact continuous_finsetSum _ fun σ _ =>
      (continuous_gibbsProb_J_with J h u v σ).mul
        ((continuous_const.sub (continuous_finsetSum _ fun τ _ =>
          (continuous_gibbsProb_J_with J h u v τ).mul continuous_const)).pow 2)
  have hV0_one : variance (J_with J u v t₀) h f₀ = 1 := by
    rw [variance_eq_ip_of_expect_zero _ _ hf₀S.1]; exact hf₀S.2
  -- Uniform lower bound c₀ > 0 on gibbsProb on [t₀ - 1, t₀ + 1]
  have hc0_exists : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1),
      ∀ σ : Config V, c₀ ≤ gibbsProb (J_with J u v t) h σ := by
    have heach : ∀ σ : Config V, ∃ c : ℝ, 0 < c ∧
        ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1), c ≤ gibbsProb (J_with J u v t) h σ := by
      intro σ
      obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn
        (⟨t₀, by constructor <;> linarith⟩ : (Set.Icc (t₀ - 1) (t₀ + 1)).Nonempty)
        (continuous_gibbsProb_J_with J h u v σ).continuousOn
      exact ⟨gibbsProb (J_with J u v tm) h σ, gibbsProb_pos _ _ _, fun t ht => hmin ht⟩
    choose c hc_pos hc_le using heach
    have hne_cfg : (Finset.univ : Finset (Config V)).Nonempty :=
      ⟨fun _ => false, Finset.mem_univ _⟩
    let c₀ := (Finset.univ : Finset (Config V)).inf' hne_cfg c
    refine ⟨c₀, ?_, ?_⟩
    · exact (Finset.lt_inf'_iff hne_cfg).mpr fun σ _ => hc_pos σ
    · intro t ht σ
      exact le_trans (Finset.inf'_le c (Finset.mem_univ σ)) (hc_le σ t ht)
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := hc0_exists
  -- Now prove ContinuousAt via Metric.continuousAt_iff
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- Upper bound from f₀: ∃ δ₁ > 0 such that |t - t₀| < δ₁ → gap t < gap t₀ + ε
  have hupper : ∃ δ₁ > 0, ∀ t, |t - t₀| < δ₁ →
      spectralGap (J_with J u v t) h < spectralGap (J_with J u v t₀) h + ε := by
    have hq : ContinuousAt (fun t => dirichletForm (J_with J u v t) h f₀ /
        variance (J_with J u v t) h f₀) t₀ :=
      hcont_E0.continuousAt.div hcont_V0.continuousAt (by rw [hV0_one]; norm_num)
    obtain ⟨δa, hδa, ha⟩ := Metric.continuousAt_iff.mp hq ε hε
    obtain ⟨δb, hδb, hb⟩ := Metric.continuousAt_iff.mp hcont_V0.continuousAt (1 / 2) (by norm_num)
    refine ⟨min δa δb, lt_min hδa hδb, fun t ht => ?_⟩
    have hta : dist t t₀ < δa := by rw [Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_left _ _)
    have htb : dist t t₀ < δb := by rw [Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_right _ _)
    have hVt : 0 < variance (J_with J u v t) h f₀ := by
      have h1 := hb htb; rw [Real.dist_eq, hV0_one] at h1; linarith [(abs_lt.mp h1).1]
    have hle := (le_div_iff₀ hVt).mpr (spectralGap_le_rayleigh (J_with J u v t) h hVt)
    have h2 := ha hta; rw [Real.dist_eq, hV0_one, div_one, hf₀_gap] at h2
    linarith [(abs_lt.mp h2).2]
  -- Lower bound: uniform approximation of variance and dirichletForm on B = {f | ∀ σ, (f σ)^2 ≤ c₀⁻¹}
  have hlower : ∃ δ₂ > 0, ∀ t, |t - t₀| < δ₂ →
      spectralGap (J_with J u v t₀) h - ε < spectralGap (J_with J u v t) h := by
    set g₀_val := spectralGap (J_with J u v t₀) h
    have hg₀_nn : 0 ≤ g₀_val := by
      rw [← hf₀_gap]; exact dirichletForm_nonneg _ _ _
    set M := c₀⁻¹
    have hM_pos : 0 < M := inv_pos.mpr hc₀_pos
    set Ncfg : ℝ := (Fintype.card (Config V) : ℝ)
    set Nv : ℝ := (Fintype.card V : ℝ)
    have hNcfg : 0 < Ncfg := Nat.cast_pos.mpr Fintype.card_pos
    have hNv : 0 < Nv := Nat.cast_pos.mpr Fintype.card_pos
    -- Choose η > 0 so that if |p_t - p_0| < η and |p_t r_t - p_0 r_0| < η everywhere,
    -- then for any f with expect_t f = 0, ip_t f f = 1 (hence (f σ)^2 ≤ M):
    --   |variance_{t₀} f - 1| < δ_v  and  |E_{t₀}(f) - E_t(f)| < ε / 2
    -- where δ_v * g₀_val < ε / 2 and δ_v < 1/2.
    set δv : ℝ := min (1 / 2) (ε / (4 * (g₀_val + 1)))
    have hδv_pos : 0 < δv := lt_min (by norm_num) (by positivity)
    set η₁ : ℝ := δv / (2 * Ncfg * M + 2 * Ncfg ^ 2 * M + 1)
    set η₂ : ℝ := ε / (8 * Nv * Ncfg * M + 1)
    have hη₁ : 0 < η₁ := by positivity
    have hη₂ : 0 < η₂ := by positivity
    -- Pick δ₂ ∈ (0, 1] such that for |t - t₀| < δ₂, every gibbsProb diff < η₁ and every weight*rate diff < η₂
    have hδ_p : ∃ δ > 0, ∀ t, |t - t₀| < δ →
        ∀ σ : Config V, |gibbsProb (J_with J u v t) h σ - gibbsProb (J_with J u v t₀) h σ| < η₁ := by
      have h1 : ∀ σ : Config V, ∃ d > 0, ∀ t, |t - t₀| < d →
          |gibbsProb (J_with J u v t) h σ - gibbsProb (J_with J u v t₀) h σ| < η₁ := by
        intro σ
        obtain ⟨d, hd, hcont⟩ := Metric.continuousAt_iff.mp
          (continuous_gibbsProb_J_with J h u v σ).continuousAt η₁ hη₁
        exact ⟨d, hd, fun t ht => by simpa [Real.dist_eq] using hcont (by simpa [Real.dist_eq] using ht)⟩
      choose d hd_pos hd_spec using h1
      let dmin := (Finset.univ : Finset (Config V)).inf' ⟨fun _ => false, Finset.mem_univ _⟩ d
      refine ⟨dmin, (Finset.lt_inf'_iff _).mpr fun σ _ => hd_pos σ, fun t ht σ =>
        hd_spec σ t (lt_of_lt_of_le ht (Finset.inf'_le d (Finset.mem_univ σ)))⟩
    have hδ_pr : ∃ δ > 0, ∀ t, |t - t₀| < δ →
        ∀ x : V, ∀ σ : Config V,
          |gibbsProb (J_with J u v t) h σ * flipRate (J_with J u v t) h x σ -
           gibbsProb (J_with J u v t₀) h σ * flipRate (J_with J u v t₀) h x σ| < η₂ := by
      have h1 : ∀ p : V × Config V, ∃ d > 0, ∀ t, |t - t₀| < d →
          |gibbsProb (J_with J u v t) h p.2 * flipRate (J_with J u v t) h p.1 p.2 -
           gibbsProb (J_with J u v t₀) h p.2 * flipRate (J_with J u v t₀) h p.1 p.2| < η₂ := by
        intro p
        have hc := ((continuous_gibbsProb_J_with J h u v p.2).mul
          (continuous_flipRate_J_with J h u v p.1 p.2)).continuousAt (x := t₀)
        obtain ⟨d, hd, hcont⟩ := Metric.continuousAt_iff.mp hc η₂ hη₂
        exact ⟨d, hd, fun t ht => by simpa [Real.dist_eq] using hcont (by simpa [Real.dist_eq] using ht)⟩
      choose d hd_pos hd_spec using h1
      obtain ⟨x₀⟩ := ‹Nonempty V›
      let dmin := (Finset.univ : Finset (V × Config V)).inf' ⟨(x₀, fun _ => false), Finset.mem_univ _⟩ d
      refine ⟨dmin, (Finset.lt_inf'_iff _).mpr fun p _ => hd_pos p, fun t ht x σ =>
        hd_spec (x, σ) t (lt_of_lt_of_le ht (Finset.inf'_le d (Finset.mem_univ (x, σ))))⟩
    obtain ⟨δp, hδp, hp_spec⟩ := hδ_p
    obtain ⟨δpr, hδpr, hpr_spec⟩ := hδ_pr
    refine ⟨min 1 (min δp δpr), lt_min zero_lt_one (lt_min hδp hδpr), fun t ht => ?_⟩
    have ht1 : t ∈ Set.Icc (t₀ - 1) (t₀ + 1) := by
      have h1 : |t - t₀| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
      constructor <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2]
    have htp : |t - t₀| < δp := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
    have htpr : |t - t₀| < δpr := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
    -- Take a minimizer ft at t
    obtain ⟨ft, hftS, hftmin⟩ := (isCompact_unitSphere (J_with J u v t) h).exists_isMinOn
      (by obtain ⟨f, h1, h2⟩ := exists_unit_zero_mean (J_with J u v t) h; exact ⟨f, h1, h2⟩)
      (continuous_dirichletForm (J_with J u v t) h).continuousOn
    have hft_gap : dirichletForm (J_with J u v t) h ft = spectralGap (J_with J u v t) h := by
      apply le_antisymm
      · apply le_csInf
        · exact ⟨dirichletForm (J_with J u v t) h ft, ft,
            by rw [variance_eq_ip_of_expect_zero _ _ hftS.1]; exact hftS.2, rfl⟩
        · rintro r ⟨f, hvf, rfl⟩
          set f' : Config V → ℝ := fun σ => f σ - expect (J_with J u v t) h f
          have hf'S : expect (J_with J u v t) h f' = 0 ∧ ip (J_with J u v t) h f' f' = 1 :=
            ⟨by dsimp only [f']; rw [expect_sub_const]; ring,
             by rw [← variance_eq_ip_of_expect_zero _ _ (by dsimp only [f']; rw [expect_sub_const]; ring)]
                dsimp only [f']; rw [variance_sub_const, hvf]⟩
          simpa [f', dirichletForm_sub_const] using hftmin hf'S
      · exact spectralGap_le_dirichletForm _ _
          (by rw [variance_eq_ip_of_expect_zero _ _ hftS.1]; exact hftS.2)
    -- Bound (ft σ)^2 ≤ M
    have hft_bd : ∀ σ : Config V, (ft σ) ^ 2 ≤ M := by
      intro σ
      have hterm : gibbsProb (J_with J u v t) h σ * (ft σ) ^ 2 ≤ 1 := by
        have h1 : gibbsProb (J_with J u v t) h σ * (ft σ) ^ 2 ≤
            ∑ τ : Config V, gibbsProb (J_with J u v t) h τ * (ft τ) ^ 2 :=
          Finset.single_le_sum (fun τ _ => mul_nonneg (gibbsProb_pos _ _ τ).le (sq_nonneg _))
            (Finset.mem_univ σ)
        have h2 : ∑ τ : Config V, gibbsProb (J_with J u v t) h τ * (ft τ) ^ 2 =
            ip (J_with J u v t) h ft ft := by
          unfold ip; apply Finset.sum_congr rfl; intro τ _; ring
        linarith [hftS.2]
      have hc_le := hc₀_le t ht1 σ
      have h3 : c₀ * (ft σ) ^ 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)) hterm
      dsimp only [M]
      rw [← one_div, le_div_iff₀ hc₀_pos]
      linarith
    -- Bound |variance_{t₀} ft - 1| ≤ δv
    have hVt0_ge : 1 - δv ≤ variance (J_with J u v t₀) h ft := by
      rw [variance_eq_secondMoment_sub_sq]
      -- Second moment diff:
      have h2m : |expect (J_with J u v t₀) h (fun σ => (ft σ) ^ 2) - 1| ≤ Ncfg * η₁ * M := by
        have heq1 : (1 : ℝ) = expect (J_with J u v t) h (fun σ => (ft σ) ^ 2) := by
          rw [← hftS.2]; unfold ip expect; apply Finset.sum_congr rfl; intro σ _; ring
        rw [heq1]; unfold expect; rw [← Finset.sum_sub_distrib]
        calc |∑ σ : Config V, (gibbsProb (J_with J u v t₀) h σ * (ft σ) ^ 2 -
                gibbsProb (J_with J u v t) h σ * (ft σ) ^ 2)|
            ≤ ∑ σ : Config V, |gibbsProb (J_with J u v t₀) h σ * (ft σ) ^ 2 -
                gibbsProb (J_with J u v t) h σ * (ft σ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ σ : Config V, η₁ * M := by
              apply Finset.sum_le_sum; intro σ _
              have hfac : gibbsProb (J_with J u v t₀) h σ * (ft σ) ^ 2 -
                  gibbsProb (J_with J u v t) h σ * (ft σ) ^ 2 =
                  -(gibbsProb (J_with J u v t) h σ - gibbsProb (J_with J u v t₀) h σ) * (ft σ) ^ 2 := by ring
              rw [hfac, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (ft σ))]
              exact mul_le_mul (hp_spec t htp σ).le (hft_bd σ) (sq_nonneg _) hη₁.le
          _ = Ncfg * η₁ * M := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      -- Mean square bound: |expect_{t₀} ft| ≤ Ncfg * η₁ * √M, so (expect_{t₀} ft)^2 ≤ Ncfg^2 * η₁^2 * M ≤ Ncfg^2 * η₁ * M (since η₁ ≤ 1)
      have hη₁_le1 : η₁ ≤ 1 := by
        dsimp only [η₁]
        have hδv_le : δv ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
        have hden : 1 ≤ 2 * Ncfg * M + 2 * Ncfg ^ 2 * M + 1 := by
          linarith [mul_nonneg hNcfg.le hM_pos.le, mul_nonneg (sq_nonneg Ncfg) hM_pos.le]
        exact (div_le_one (by positivity)).mpr (by linarith)
      have h1m_sq : (expect (J_with J u v t₀) h ft) ^ 2 ≤ Ncfg ^ 2 * η₁ * M := by
        have h1m : |expect (J_with J u v t₀) h ft| ≤ Ncfg * η₁ * Real.sqrt M := by
          have heq0 : expect (J_with J u v t₀) h ft =
              expect (J_with J u v t₀) h ft - expect (J_with J u v t) h ft := by
            rw [hftS.1, sub_zero]
          rw [heq0]; unfold expect; rw [← Finset.sum_sub_distrib]
          calc |∑ σ : Config V, (gibbsProb (J_with J u v t₀) h σ * ft σ -
                  gibbsProb (J_with J u v t) h σ * ft σ)|
              ≤ ∑ σ : Config V, |gibbsProb (J_with J u v t₀) h σ * ft σ -
                  gibbsProb (J_with J u v t) h σ * ft σ| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ σ : Config V, η₁ * Real.sqrt M := by
                apply Finset.sum_le_sum; intro σ _
                have hfac : gibbsProb (J_with J u v t₀) h σ * ft σ -
                    gibbsProb (J_with J u v t) h σ * ft σ =
                    -(gibbsProb (J_with J u v t) h σ - gibbsProb (J_with J u v t₀) h σ) * ft σ := by ring
                rw [hfac, abs_mul, abs_neg]
                have hfs : |ft σ| ≤ Real.sqrt M := by
                  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hft_bd σ)
                exact mul_le_mul (hp_spec t htp σ).le hfs (abs_nonneg _) hη₁.le
            _ = Ncfg * η₁ * Real.sqrt M := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        have hsq1 : (expect (J_with J u v t₀) h ft) ^ 2 ≤ (Ncfg * η₁ * Real.sqrt M) ^ 2 := by
          rw [← sq_abs (expect (J_with J u v t₀) h ft)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1m 2
        have hsq2 : (Ncfg * η₁ * Real.sqrt M) ^ 2 = Ncfg ^ 2 * η₁ ^ 2 * M := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hM_pos.le]
        have hsq3 : η₁ ^ 2 ≤ η₁ := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hsq3 (mul_nonneg (sq_nonneg Ncfg) hM_pos.le)]
      have hsum_bd : Ncfg * η₁ * M + Ncfg ^ 2 * η₁ * M ≤ δv := by
        have h1 : Ncfg * η₁ * M + Ncfg ^ 2 * η₁ * M = η₁ * (Ncfg * M + Ncfg ^ 2 * M) := by ring
        rw [h1]; dsimp only [η₁]
        have hden_pos : 0 < 2 * Ncfg * M + 2 * Ncfg ^ 2 * M + 1 := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        nlinarith [mul_nonneg hNcfg.le hM_pos.le, mul_nonneg (sq_nonneg Ncfg) hM_pos.le]
      linarith [(abs_le.mp h2m).1]
    -- Bound |E_{t₀} ft - E_t ft| ≤ ε / 2
    have hE_diff : dirichletForm (J_with J u v t₀) h ft - dirichletForm (J_with J u v t) h ft ≤ ε / 2 := by
      unfold dirichletForm dirichletSite
      rw [← Finset.sum_sub_distrib]
      calc ∑ x : V, ((1 / 2 : ℝ) * ∑ σ : Config V,
              gibbsProb (J_with J u v t₀) h σ * flipRate (J_with J u v t₀) h x σ * (ft σ - ft (flip σ x)) ^ 2 -
            (1 / 2 : ℝ) * ∑ σ : Config V,
              gibbsProb (J_with J u v t) h σ * flipRate (J_with J u v t) h x σ * (ft σ - ft (flip σ x)) ^ 2)
          ≤ ∑ x : V, (1 / 2 : ℝ) * ∑ σ : Config V, η₂ * (4 * M) := by
            apply Finset.sum_le_sum; intro x _
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Finset.sum_le_sum; intro σ _
            have hfac : gibbsProb (J_with J u v t₀) h σ * flipRate (J_with J u v t₀) h x σ * (ft σ - ft (flip σ x)) ^ 2 -
                gibbsProb (J_with J u v t) h σ * flipRate (J_with J u v t) h x σ * (ft σ - ft (flip σ x)) ^ 2 =
                -(gibbsProb (J_with J u v t) h σ * flipRate (J_with J u v t) h x σ -
                  gibbsProb (J_with J u v t₀) h σ * flipRate (J_with J u v t₀) h x σ) * (ft σ - ft (flip σ x)) ^ 2 := by ring
            have hdiff_sq : (ft σ - ft (flip σ x)) ^ 2 ≤ 4 * M := by
              nlinarith [sq_nonneg (ft σ + ft (flip σ x)), hft_bd σ, hft_bd (flip σ x)]
            have habs := le_abs_self (-(gibbsProb (J_with J u v t) h σ * flipRate (J_with J u v t) h x σ -
              gibbsProb (J_with J u v t₀) h σ * flipRate (J_with J u v t₀) h x σ))
            rw [abs_neg] at habs
            rw [hfac]
            exact mul_le_mul (le_trans habs (hpr_spec t htpr x σ).le) hdiff_sq (sq_nonneg _) hη₂.le
        _ = 2 * Nv * Ncfg * M * η₂ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ ε / 2 := by
            dsimp only [η₂]
            have hden : 0 < 8 * Nv * Ncfg * M + 1 := by positivity
            rw [mul_div_assoc', div_le_iff₀ hden]
            nlinarith [mul_nonneg (mul_nonneg hNv.le hNcfg.le) hM_pos.le]
    -- Combine: g₀_val * (1 - δv) ≤ g₀_val * Var_{t₀}(ft) ≤ E_{t₀}(ft) ≤ E_t(ft) + ε / 2
    have hVt0_pos : 0 < variance (J_with J u v t₀) h ft := by
      have hδv_half : δv ≤ 1 / 2 := min_le_left _ _
      linarith
    have hray := spectralGap_le_rayleigh (J_with J u v t₀) h hVt0_pos
    have hδv_prod : δv * g₀_val ≤ ε / 4 := by
      have h1 : δv ≤ ε / (4 * (g₀_val + 1)) := min_le_right _ _
      have h2 : δv * (g₀_val + 1) ≤ ε / 4 := by
        have hden : 0 < g₀_val + 1 := by linarith
        calc δv * (g₀_val + 1) ≤ (ε / (4 * (g₀_val + 1))) * (g₀_val + 1) :=
              mul_le_mul_of_nonneg_right h1 hden.le
          _ = ε / 4 := by field_simp
      nlinarith
    have h3 : g₀_val * (1 - δv) ≤ g₀_val * variance (J_with J u v t₀) h ft :=
      mul_le_mul_of_nonneg_left hVt0_ge hg₀_nn
    linarith [h3, hray, hE_diff, hft_gap, hδv_prod]
  obtain ⟨δ₁, hδ₁, hu⟩ := hupper
  obtain ⟨δ₂, hδ₂, hl⟩ := hlower
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have h1 := hu t (lt_of_lt_of_le ht (min_le_left _ _))
  have h2 := hl t (lt_of_lt_of_le ht (min_le_right _ _))
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- General upper-barrier antitone lemma: if `φ` is continuous on `[a, b]` and at every `t ∈ [a, b)`
there is an upper barrier `ψ ≥ φ` with `ψ t = φ t` and `ψ'(t) ≤ 0`, then `φ b ≤ φ a`. -/
lemma antitone_of_upper_barrier_deriv_nonpos {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b))
    (hbarrier : ∀ t ∈ Set.Ico a b,
      ∃ (ψ : ℝ → ℝ) (d : ℝ), d ≤ 0 ∧ ψ t = φ t ∧
        (∀ s ∈ Set.Icc a b, φ s ≤ ψ s) ∧ HasDerivAt ψ d t) :
    φ b ≤ φ a := by
  suffices hε : ∀ ε : ℝ, 0 < ε → φ b ≤ φ a + ε * (b - a) by
    by_contra hlt
    push Not at hlt
    by_cases heq : a = b
    · subst heq; linarith
    · have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
      have h1 := hε ((φ b - φ a) / (2 * (b - a))) (by positivity)
      have h2 : (φ b - φ a) / (2 * (b - a)) * (b - a) = (φ b - φ a) / 2 := by
        field_simp
      linarith
  intro ε hε
  let S : Set ℝ := { x ∈ Set.Icc a b | φ x ≤ φ a + ε * (x - a) }
  have haS : a ∈ S := ⟨⟨le_refl a, hab⟩, by simp⟩
  have hS_bdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  set c := sSup S
  have ha_le_c : a ≤ c := le_csSup hS_bdd haS
  have hc_le_b : c ≤ b := csSup_le ⟨a, haS⟩ fun x hx => hx.1.2
  have hS_closed : IsClosed S := by
    have hcont_diff : ContinuousOn (fun x => φ x - (φ a + ε * (x - a))) (Set.Icc a b) :=
      hcont.sub (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    have hpre := hcont_diff.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
    convert hpre using 1
    ext x; simp [S, Set.mem_Icc]
  have hcS : c ∈ S := hS_closed.csSup_mem ⟨a, haS⟩ hS_bdd
  by_cases hcb : c = b
  · rw [← hcb]; exact hcS.2
  · exfalso
    have hclt : c < b := lt_of_le_of_ne hc_le_b hcb
    obtain ⟨ψ, d, hd, hψc, hle_ψ, hderiv⟩ := hbarrier c ⟨ha_le_c, hclt⟩
    have hderiv_sub : HasDerivAt (fun s => ψ s - (φ a + ε * (s - a))) (d - ε) c := by
      have hlin : HasDerivAt (fun s => φ a + ε * (s - a)) ε c := by
        simpa [mul_one] using (((hasDerivAt_id c).sub_const a).const_mul ε).const_add (φ a)
      exact hderiv.sub hlin
    have hneg : d - ε < 0 := by linarith
    have hslope := hderiv_sub.tendsto_slope_zero_right
    obtain ⟨δ, hδ, hstep⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (ε - d) (by linarith)
    set t := min (b - c) (δ / 2)
    have ht_pos : 0 < t := lt_min (sub_pos.mpr hclt) (by linarith)
    have ht_lt : t < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hdist : dist t 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt
    have hval := hstep (Set.mem_Ioi.mpr ht_pos) hdist
    rw [Real.dist_eq] at hval
    have hlt0 : t⁻¹ * ((ψ (c + t) - (φ a + ε * (c + t - a))) -
        (ψ c - (φ a + ε * (c - a)))) < 0 := by
      have h1 := (abs_lt.mp hval).2
      simp only [smul_eq_mul] at h1
      linarith
    have hnum_neg : (ψ (c + t) - (φ a + ε * (c + t - a))) -
        (ψ c - (φ a + ε * (c - a))) < 0 := by
      have hinv : 0 < t⁻¹ := inv_pos.mpr ht_pos
      nlinarith
    have hct_mem : c + t ∈ Set.Icc a b := ⟨by linarith, by linarith [min_le_left (b - c) (δ / 2)]⟩
    have hct_S : c + t ∈ S := by
      refine ⟨hct_mem, ?_⟩
      have h1 := hle_ψ (c + t) hct_mem
      have h2 := hcS.2
      linarith
    have hle_sup : c + t ≤ c := le_csSup hS_bdd hct_S
    linarith

/-! ### Main Theorems: Universal Leaf-Edge Monotonicity and Heterogeneous Stars -/

/-- **Main theorem.**
For any finite simple graph on vertex set `V` with ferromagnetic couplings `J ≥ 0` (symmetric,
zero diagonal), any pendant leaf `v` attached only to `u ≠ v`, and any external field `h`
vanishing at the leaf (`h v = 0`), the continuous-time heat-bath Glauber spectral gap is
monotone non-increasing in the leaf edge coupling `J_{uv} ≥ 0`. -/
theorem spectralGap_antitone_leaf
    (J : V → V → ℝ) (h : V → ℝ) (u v : V)
    (hsym : ∀ x y, J x y = J y x)
    (hdiag : ∀ x, J x x = 0)
    (hferro : ∀ x y, 0 ≤ J x y)
    (huv : u ≠ v)
    (hleaf : ∀ w, w ≠ u → J v w = 0)
    (hhv : h v = 0)
    {J₁ J₂ : ℝ} (hJ₁ : 0 ≤ J₁) (hle : J₁ ≤ J₂) :
    spectralGap (J_with J u v J₂) h ≤ spectralGap (J_with J u v J₁) h := by
  have : Nonempty V := ⟨u⟩
  apply antitone_of_upper_barrier_deriv_nonpos hle
    (continuous_spectralGap_J_with J h u v).continuousOn
  intro t ht
  have ht_nn : 0 ≤ t := le_trans hJ₁ ht.1
  have hferro_t : ∀ x y, 0 ≤ J_with J u v t x y := by
    intro x y; unfold J_with
    split_ifs
    · exact ht_nn
    · exact hferro x y
  obtain ⟨f, hf_mono, hf_var, hf_gap⟩ := exists_monotone_minimizer
    (J_with_symm hsym u v t) (J_with_diag hdiag huv t) hferro_t h
  obtain ⟨d, hd, hderiv⟩ :=
    exists_hasDerivAt_dirichletForm_fTilde_nonpos J h u v hsym hdiag huv hleaf hhv ht_nn hf_mono
  refine ⟨fun s => dirichletForm (J_with J u v s) h (fTilde t s u v f), d, hd, ?_, ?_, hderiv⟩
  · dsimp only
    have hself : fTilde t t u v f = f := funext fun σ => fTilde_self t u v f σ
    rw [hself, hf_gap]
  · intro s _
    apply spectralGap_le_dirichletForm
    rw [variance_fTilde J h u v hsym huv hleaf hhv t s f, hf_var]

/-- Heterogeneous star coupling matrix on `Fin (k + 1)` with hub `0` and leaves `1, ..., k`. -/
def starCoupling {k : ℕ} (w : Fin k → ℝ) (x y : Fin (k + 1)) : ℝ :=
  if hx : x = 0 then
    if hy : y = 0 then 0 else w (y.pred hy)
  else
    if y = 0 then w (x.pred hx) else 0

/-- **Corollary (All Heterogeneous Ferromagnetic Stars `K_{1,k}`):**
For any `k ≥ 1`, any nonnegative leaf couplings `w : Fin k → ℝ`, any external field `h`
vanishing on leaf `i.succ`, increasing the coupling on leaf edge `(0, i.succ)` from `J₁ ≥ 0`
to `J₂ ≥ J₁` cannot increase the continuous-time heat-bath Glauber spectral gap. -/
theorem spectralGap_star_antitone {k : ℕ} (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j)
    (h : Fin (k + 1) → ℝ) (i : Fin k) (hhi : h i.succ = 0)
    {J₁ J₂ : ℝ} (hJ₁ : 0 ≤ J₁) (hle : J₁ ≤ J₂) :
    spectralGap (J_with (starCoupling w) 0 i.succ J₂) h ≤
      spectralGap (J_with (starCoupling w) 0 i.succ J₁) h := by
  apply spectralGap_antitone_leaf (starCoupling w) h 0 i.succ
  · intro x y; unfold starCoupling
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
  · intro x; unfold starCoupling
    by_cases hx : x = 0 <;> simp [hx]
  · intro x y; unfold starCoupling
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, hw]
  · exact (Fin.succ_ne_zero i).symm
  · intro y hy; unfold starCoupling
    simp [Fin.succ_ne_zero i, hy]
  · exact hhi
  · exact hJ₁
  · exact hle

end SpectralGap

end IsingLeafMonotonicity
