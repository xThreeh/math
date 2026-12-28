import ZeilbergerUnfairBet.Fixed.Rigid

/-!
# Uniform decay of the powers of the step on a compact set that does not contain 1
-/

open Finset Filter Topology

namespace LittFixed

variable {q l : ℕ} {A B : Fin l → Fin q}

noncomputable def stepC (A B : Fin l → Fin q) (t : ℂ) : ((Fin l → Fin q) → ℂ) →L[ℂ] ((Fin l → Fin q) → ℂ) :=
  LinearMap.toContinuousLinearMap (stepL A B t)

theorem stepC_apply (t : ℂ) (f : (Fin l → Fin q) → ℂ) (u : Fin l → Fin q) :
    stepC A B t f u = (q : ℂ)⁻¹ * ∑ c, t ^ sc A B (push u c) * f (push u c) := rfl

theorem stepC_norm (hq : 0 < q) {t : ℂ} (ht : ‖t‖ = 1) : ‖stepC A B t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro u
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  rw [stepC_apply, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hq0]
  calc _ ≤ ∑ _c : Fin q, ‖f‖ := (norm_sum_le _ _).trans (sum_le_sum fun c _ => by
          rw [norm_mul, norm_zpow, ht, one_zpow, one_mul]; exact norm_le_pi_norm f _)
    _ = _ := by simp

theorem stepC_continuousOn : ContinuousOn (fun t : ℂ => stepC A B t) {t | t ≠ 0} := by
  rw [continuousOn_clm_apply]
  intro f
  rw [continuousOn_pi]
  intro u
  simp only [stepC_apply]
  refine continuousOn_const.mul ?_
  have h : ∀ c, ContinuousOn (fun t : ℂ => t ^ sc A B (push u c) * f (push u c)) {t | t ≠ 0} := fun c =>
    (continuousOn_id.zpow₀ _ fun t ht => Or.inl ht).mul continuousOn_const
  exact continuousOn_finsetSum _ fun c _ => h c

/-- Occurrences of `A` and `B` do not alternate. -/
def Free (A B : Fin l → Fin q) : Prop :=
  ¬ ∃ φ : (Fin l → Fin q) → ℤ, (∀ v, φ v = 0 ∨ φ v = 1) ∧ ∀ u c, sc A B (push u c) = φ (push u c) - φ u

theorem exists_pow_lt (hq : 0 < q) (hl : 0 < l) (hAB : A ≠ B) (hd : ∃ d : Fin q, (fun _ => d) ≠ A ∧ (fun _ => d) ≠ B)
    (hF : Free A B) {t : ℂ} (ht : ‖t‖ = 1) (ht1 : t ≠ 1) : ∃ m, ‖stepC A B t ^ m‖ < 1 := by
  have : Nonempty (Fin l → Fin q) := ⟨A⟩
  have hsp : spectralRadius ℂ (stepC A B t) < 1 := by
    obtain ⟨k, hk, hk2⟩ := spectrum.exists_eNorm_eq_spectralRadius (stepC A B t)
    rw [← hk2, ← ofReal_norm]
    have h1 : ‖k‖ ≤ 1 := (spectrum.norm_le_norm_of_mem hk).trans (stepC_norm hq ht)
    refine lt_of_le_of_ne (ENNReal.ofReal_le_one.2 h1) fun h2 => hF ?_
    have h3 : ‖k‖ = 1 := ENNReal.ofReal_eq_one.1 h2
    have h4 : k ∈ spectrum ℂ (stepL A B t) := by
      have e : (Module.End.toContinuousLinearMap ((Fin l → Fin q) → ℂ) : _ ≃ₐ[ℂ] _) (stepL A B t) = stepC A B t := rfl
      rw [← e, AlgEquiv.spectrum_eq] at hk
      exact hk
    obtain ⟨f, hf⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.2 h4).exists_hasEigenvector
    exact rigid hq hl hAB hd ht ht1 h3 hf.2 hf.apply_eq_smul
  have h1 := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius (stepC A B t)
  obtain ⟨m, hm, hm0⟩ := ((h1.eventually (gt_mem_nhds hsp)).and (eventually_gt_atTop 0)).exists
  refine ⟨m, ?_⟩
  by_contra h2
  have h3 : (1 : ENNReal) ≤ ‖stepC A B t ^ m‖₊ := by exact_mod_cast not_lt.1 h2
  exact absurd hm (not_lt.2 (ENNReal.one_le_rpow h3 (by positivity)))

theorem pow_anti (hq : 0 < q) {t : ℂ} (ht : ‖t‖ = 1) {m n : ℕ} (h : m ≤ n) :
    ‖stepC A B t ^ n‖ ≤ ‖stepC A B t ^ m‖ := by
  have : Nonempty (Fin l → Fin q) := ⟨A⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (stepC_norm hq ht))

theorem uniform_decay (hq : 0 < q) (hl : 0 < l) (hAB : A ≠ B) (hd : ∃ d : Fin q, (fun _ => d) ≠ A ∧ (fun _ => d) ≠ B)
    (hF : Free A B) {K : Set ℂ} (hK : IsCompact K) (hK1 : ∀ t ∈ K, ‖t‖ = 1 ∧ t ≠ 1) :
    ∃ m r, 0 < m ∧ 0 ≤ r ∧ r < 1 ∧ ∀ t ∈ K, ∀ n, ‖stepC A B t ^ (m * n)‖ ≤ r ^ n := by
  have : Nonempty (Fin l → Fin q) := ⟨A⟩
  have hcont : ∀ m, ContinuousOn (fun t : ℂ => ‖stepC A B t ^ m‖) K := fun m =>
    ((stepC_continuousOn.mono fun t ht => norm_pos_iff.1 (by rw [(hK1 t ht).1]; exact one_pos)).pow m).norm
  have hm : ∃ m, ∀ t ∈ K, ‖stepC A B t ^ m‖ < 1 := by
    refine hK.induction_on (p := fun s => ∃ m, ∀ t ∈ s ∩ K, ‖stepC A B t ^ m‖ < 1) ⟨0, by simp⟩ ?_ ?_ ?_ |>.imp fun m h t ht => h t ⟨ht, ht⟩
    · rintro s s' h ⟨m, hm⟩; exact ⟨m, fun t ht => hm t ⟨h ht.1, ht.2⟩⟩
    · rintro s s' ⟨m, hm⟩ ⟨m', hm'⟩
      refine ⟨max m m', fun t ht => ?_⟩
      rcases ht.1 with h | h
      · exact (pow_anti hq (hK1 t ht.2).1 (le_max_left _ _)).trans_lt (hm t ⟨h, ht.2⟩)
      · exact (pow_anti hq (hK1 t ht.2).1 (le_max_right _ _)).trans_lt (hm' t ⟨h, ht.2⟩)
    · intro t ht
      obtain ⟨m, h⟩ := exists_pow_lt hq hl hAB hd hF (hK1 t ht).1 (hK1 t ht).2
      have h2 := (hcont m t ht).eventually (gt_mem_nhds h)
      exact ⟨_, h2, m, fun s hs => hs.1⟩
  obtain ⟨m, hm⟩ := hm
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 0, one_pos, le_rfl, one_pos, by simp⟩
  obtain ⟨t0, ht0, hmax⟩ := hK.exists_isMaxOn hne (hcont (m + 1))
  refine ⟨m + 1, ‖stepC A B t0 ^ (m + 1)‖, by omega, norm_nonneg _,
    (pow_anti hq (hK1 t0 ht0).1 (by omega)).trans_lt (hm t0 ht0), fun t ht n => ?_⟩
  rw [pow_mul]
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hmax ht) n)

end LittFixed
