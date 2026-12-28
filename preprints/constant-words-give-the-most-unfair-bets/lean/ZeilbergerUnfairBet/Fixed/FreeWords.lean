import ZeilbergerUnfairBet.Fixed.Link

/-!
# The occurrences of two words do not alternate when the variance grows
-/

open Finset Function LittThreshold Filter

namespace LittFixed

set_option linter.unusedSectionVars false

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q}

theorem norm_pt (τ : ℝ) : ‖pt τ‖ = 1 := by
  rw [pt_eq, norm_div, norm_neg, norm_hp_neg, div_self (norm_ne_zero_iff.2 (hp_ne τ))]

theorem zpow_near (τ : ℝ) (s : ℤ) : ‖1 - pt τ ^ s‖ ≤ |s| / ‖hp τ‖ := by
  have hn : 0 < ‖hp τ‖ := norm_pos_iff.2 (hp_ne τ)
  have h1 : ‖1 - pt τ‖ = 1 / ‖hp τ‖ := by
    rw [eq_div_iff hn.ne', ← norm_mul, one_sub_pt, norm_one]
  have h2 : ‖1 - (pt τ)⁻¹‖ = 1 / ‖hp τ‖ := by
    rw [eq_div_iff hn.ne', ← norm_hp_neg, ← norm_mul, one_sub_inv_pt, norm_one]
  rcases Int.eq_nat_or_neg s with ⟨n, rfl | rfl⟩
  · have := norm_one_sub_pow (norm_pt τ).le n
    rw [h1] at this
    simpa [div_eq_mul_inv] using this
  · have := norm_one_sub_pow (w := (pt τ)⁻¹) (by rw [norm_inv, norm_pt, inv_one]) n
    rw [h2] at this
    simpa [div_eq_mul_inv] using this

theorem free_of_pos (hq : 2 ≤ q) (hAB : ∃ i < l, A i ≠ B i) {E : ℝ} (hE0 : 0 < E) (hE : ev (ES l A B) = E) :
    Free (res l A) (res l B) := by
  by_contra hF
  obtain ⟨n0, K, _, h⟩ := error_far hq hAB hE0 hE
  set τ : ℝ := max n0 (2 * (l + 1)) with hτ
  have hτ1 : 2 * ((l:ℝ) + 1) ≤ ‖hp τ‖ := (le_max_right _ _).trans ((le_abs_self _).trans (abs_le_hp τ))
  obtain ⟨⟨b, M, η, R, hb, hη, hR⟩, -⟩ := h τ ((le_max_left _ _).trans ((le_abs_self _).trans (abs_le_hp τ)))
  have hl : (0:ℝ) ≤ l := by positivity
  have hn : 0 < ‖hp τ‖ := by linarith
  have h1 : ∀ k, 1 / 2 ≤ ‖chi l A B (pt τ) (l + k)‖ := by
    intro k
    have h2 : ‖av (l + k) (fun x => 1 - pt τ ^ score l A B (l + k) x)‖ ≤ 1 / 2 := by
      refine av_norm _ fun x => (zpow_near τ _).trans ?_
      have h3 : ((|score l A B (l + k) x| : ℤ) : ℝ) ≤ l + 1 := by exact_mod_cast score_bounded hF k x
      rw [div_le_div_iff₀ hn (by norm_num)]
      linarith
    have h4 : av (l + k) (fun x => 1 - pt τ ^ score l A B (l + k) x) = 1 - chi l A B (pt τ) (l + k) := by
      have h5 := av_add (l + k) (fun _ => (1:ℂ)) (fun x => (-1) * pt τ ^ score l A B (l + k) x)
      have h6 : av (l + k) (fun _ : ℕ → Fin q => (1:ℂ)) = 1 := av_of_dep (n := 0) (Nat.zero_le _) (fun _ _ _ => rfl)
      rw [av_mul, h6] at h5
      simp only [chi]
      rw [show (fun x : ℕ → Fin q => 1 - pt τ ^ score l A B (l + k) x) =
        fun x => 1 + (-1) * pt τ ^ score l A B (l + k) x by funext x; ring, h5]
      ring
    rw [h4] at h2
    have h6 := norm_sub_norm_le (1:ℂ) (1 - chi l A B (pt τ) (l + k))
    rw [norm_one, sub_sub_cancel] at h6
    linarith
  obtain ⟨-, N, e, hN, -⟩ := hR.factor hb hη
  have hω : (0:ℝ) ≤ 1 + b := by linarith
  have hW : W (1 + b) (chiS l A B (pt τ)) (1 / b * 2) := by rw [e]; exact (geoS_W hb hR.re).mul hω hN
  obtain ⟨n, hn1⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 1 + b by linarith)).eventually
    (eventually_gt_atTop (1 / b * 2 * 2))).exists
  have h7 := hW.coeff_le hω (l + n)
  rw [chiS, PowerSeries.coeff_mk] at h7
  have h8 : (1 + b) ^ n ≤ (1 + b) ^ (l + n) := pow_le_pow_right₀ (by linarith) (by omega)
  have h9 : 0 < (1 + b) ^ (l + n) := by positivity
  nlinarith [h1 n]

end LittFixed
