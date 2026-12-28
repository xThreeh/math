import ZeilbergerUnfairBet.Exact.FullTail

/-!
# The bets that use the whole alphabet
-/

open Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ}

/-- The crossing as a threshold of the general theory. -/
theorem xq_isThr (hq : 2 ≤ q) (j : ℕ) : IsThr (Gq q) (En q (j + 1) / En q j) (En q j * xq hq j) := by
  obtain ⟨E1, E2⟩ := En_bd hq j
  have hc : 1 < En q (j + 1) / En q j := by rw [one_lt_div (by linarith)]; exact En_lt hq j
  obtain ⟨X, hX⟩ := exists_thr (Gq_pos hq) (Gq_le hq) hc
  have h1 : IsX q j (X / En q j) := by
    refine ⟨div_pos hX.1 (by linarith), ?_⟩
    have := hX.2.1
    rw [Jq, Jq, mul_div_cancel₀ _ (by linarith : En q j ≠ 0), this]
    congr 1; ring
  have h2 := (xq_spec hq j).unique hq h1
  rw [h2, mul_div_cancel₀ _ (by linarith : En q j ≠ 0)]; exact hX

set_option maxHeartbeats 1000000 in
/-- After the crossing `j`, the pairs without words of the classes `0, …, j` and without periods `1, …, j` lose by a margin, for all the times. -/
theorem rival_full (hq : 3 ≤ q) {j : ℕ} (hj : 1 ≤ j) {κ : ℝ} (hκ : 0 < κ) : ∃ η, 0 < η ∧ ∀ᶠ l in atTop, ∀ A B : ℕ → Fin q,
    (∃ i < l, A i ≠ B i) → 0 < gW l A B →
    (∀ c, (∀ i < l, B i = c) → (∀ i ≤ j, ¬ Cls l i A c ∧ ¬ Cls l i (rv l A) c) ∧ ∀ p ≤ j, ¬ MinPeriod l A p) → ∀ N : ℕ, 0 < N → xq (show 2 ≤ q by omega) j + κ ≤ N * c0 q l →
      ‖dlt l A B N‖ + η / Real.sqrt (N * c0 q l) ≤ gap (Gl q l) (1 + Gl q l) (N * c0 q l * En q j) + 10 ^ 31 * (l + 4) / N := by
  have hq2 : 2 ≤ q := by omega
  obtain ⟨hy0, hy1⟩ := inv_bounds hq2
  have hG := Gq_pos hq2
  have hG1 := Gq_le hq2
  have hx00 := (xq_spec hq2 j).1
  obtain ⟨E1, E2⟩ := En_bd hq2 j
  have hE0 : 0 < En q j := by linarith
  have hthr := xq_isThr hq2 j
  have hc : 1 < En q (j + 1) / En q j := by rw [one_lt_div (by linarith)]; exact En_lt hq2 j
  obtain ⟨η1, δ, hη1, hδ, hmar⟩ := margin hG hG1 hc hthr (show 0 < κ by exact hκ)
  obtain ⟨θ, hθ0, hθ1, hconst⟩ := rival_const hq2 hj (δ := δ) hδ
  obtain ⟨k, hk, hlow⟩ := gap_lower (show 0 < Gq q / 2 by linarith) (show 0 < En q j * xq hq2 j by positivity)
  set η2 := (1 - θ) * k with hη2
  have hη20 : 0 < η2 := mul_pos (by linarith) hk
  set η := min (η1 / 2) (min (η2 / 2) (k / 100)) with hη
  have n1 : η ≤ η1 / 2 := min_le_left _ _
  have n2 : η ≤ η2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have n3 : η ≤ k / 100 := (min_le_right _ _).trans (min_le_right _ _)
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨η, hη0, ?_⟩
  set t0 := min (Gq q / 1000) (min (1 / 10000) (k / 64)) with ht0
  have ht00 : 0 < t0 := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have k1 : t0 ≤ Gq q / 1000 := min_le_left _ _
  have k2 : t0 ≤ 1 / 10000 := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : t0 ≤ k / 64 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [hconst, large_ev hq2, eventually_ge_atTop 6, eventually_gt_atTop (2 * j + 2),
    (Gl_tendsto' hq2).eventually (le_mem_nhds (show Gq q * (999 / 1000) < Gq q by linarith)),
    (Gl_tendsto' hq2).eventually (lt_mem_nhds (show Gq q - δ < Gq q by linarith)),
    (half_tendsto (r := 1 / 2) (by norm_num) (by norm_num)).eventually (ge_mem_nhds ht00)] with l hconst hl hl6 hlj h3 h3' h1 A B hAB hg hcond N hN hxN
  have hh1 := Gl_lt_one hq2 l
  have hhG : Gl q l < Gq q := Gl_lt hq2 l
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  set x := N * c0 q l with hxd
  have hx0 : 0 < x := by linarith
  set X := x * En q j with hX
  have hX0 : 0 < X := by positivity
  have hXx : En q j * xq hq2 j + κ ≤ X := by rw [hX]; nlinarith
  have hsx := Real.sqrt_pos.2 hx0
  have hsX := Real.sqrt_pos.2 hX0
  have hXs : Real.sqrt X ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hx0.le, hX]; nlinarith
  have conv : ∀ a, 0 ≤ a → a / 2 / Real.sqrt x ≤ a / Real.sqrt X := fun a ha => by
    rw [div_div]; exact div_le_div_of_nonneg_left ha hsX hXs
  have hlo := hlow (Gl q l) (by linarith) hh1 X (by linarith)
  have hE := eW_ge hq2 (by omega) hg
  have hEp : 0 < eW l A B := by linarith
  have hd := delta_gap hq2 hl hAB hE hg.le hN
  rw [← mul_assoc, ← hxd] at hd
  obtain ⟨a1, a2, a3⟩ := tW_bounds hEp
  have hU := vv_nonneg l A A
  have hV := vv_nonneg l B B
  have hP := vv_nonneg l B A
  have hQ := vv_nonneg l A B
  have hT : 0 < tW l A B := lt_of_lt_of_le (by positivity) a1
  have hgV : gW l A B ≤ vv l B B := by unfold gW; linarith
  have hgg : gW l A B < 1 := hgV.trans_lt ((vv_le l B B).trans_lt hh1)
  suffices H : Ga l A B x + η / Real.sqrt x ≤ gap (Gl q l) (1 + Gl q l) X by
    have h0 : 0 ≤ Ga l A B x := by
      rw [Ga, gap_parts hg.le hgg (Real.sqrt_pos.2 hT) (by positivity)]
      exact mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun v => dens_nonneg hg.le hgg v)
    have h4 : ‖dlt l A B N‖ ≤ Ga l A B x + 10 ^ 31 * (l + 4) / N := by
      calc _ = ‖(Ga l A B x : ℂ) + (dlt l A B N - gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B))‖ := by congr 1; rw [Ga]; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real, Real.norm_of_nonneg h0]) hd)
    linarith
  have c1 : η / Real.sqrt x ≤ η1 / Real.sqrt X := le_trans (by gcongr) (conv η1 hη1.le)
  have c2 : η / Real.sqrt x ≤ η2 / Real.sqrt X := le_trans (by gcongr) (conv η2 hη20.le)
  by_cases hB : Shift l B B 1
  · have hB : ∀ i < l, B i = B 0 := by
      intro i hi
      have := shift_mul hB i 0 (by omega)
      rwa [one_mul, zero_add] at this
    obtain ⟨d1, d2⟩ := hcond _ hB
    rcases hconst A B hg _ hB d1 d2 with ⟨ρ, r1, r2⟩ | r
    · have m1 := hmar (Gl q l) h3' hhG X hXx (ρ / En q j) (by
        rw [le_div_iff₀ hE0, sub_mul, div_mul_cancel₀ _ hE0.ne']; nlinarith)
      have m2 := r2 x hx0
      rw [show X * (ρ / En q j) = x * ρ by rw [hX]; field_simp] at m1
      linarith
    · have m2 := r x hx0
      have m3 : η2 / Real.sqrt X ≤ (1 - θ) * gap (Gl q l) (1 + Gl q l) X := by
        rw [hη2, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlo (by linarith)
      rw [← hX] at m2
      linarith
  · rcases nonconst_pair hq2 (m := l / 6) (by omega) (by omega) hB (A := A) with n1' | ⟨n1', n2'⟩
    · have b1 := gap_le_small hg.le hgg hT hEp hx0
      have h4 : 1 / 2 ≤ Real.sqrt (eW l A B) := Real.le_sqrt_of_sq_le (by linarith)
      have h5 : 8 * gW l A B / Real.sqrt (eW l A B * x) ≤ k / 4 / Real.sqrt x := by
        rw [Real.sqrt_mul hEp.le, ← div_div]
        refine div_le_div_of_nonneg_right ?_ hsx.le
        rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h4)]
        calc _ ≤ k / 4 * (1 / 2) := by linarith
          _ ≤ _ := by gcongr
      have h6 := conv k hk.le
      have h7 : k / 4 / Real.sqrt x + η / Real.sqrt x ≤ k / 2 / Real.sqrt x := by
        rw [← add_div]; gcongr; linarith
      rw [Ga]; linarith
    · set t := ((1:ℝ) / 2) ^ (l / 6)
      have hq3' : (3:ℝ) ≤ q := by exact_mod_cast hq
      have hy3 : (q:ℝ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hq3'
      have hG2 : Gq q ≤ 1 / 2 := by rw [Gq]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hyG : (q:ℝ)⁻¹ * (1 + Gq q) = Gq q := by
        rw [Gq]; have : (q:ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      set y := (q:ℝ)⁻¹
      have v1 : vv l B B ≤ 26 / 100 * Gl q l := by
        have b1 : y ^ 2 ≤ Gq q / 4 * (1 - y ^ 2) := by
          have c1 : y = Gq q * (1 - y) := by linarith
          have c2 : y ^ 2 = Gq q * (1 - y) * y := by rw [← c1]; ring
          have c3 : Gq q * (1 - y) * y ≤ Gq q * (1 - y) * ((1 + y) / 4) := by
            have : 0 ≤ 1 - y := by linarith
            gcongr; linarith
          nlinarith
        have b2 : y ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ hy0.le hy3 2
        have b3 : vv l B B * (1 - y ^ 2) ≤ (Gq q / 4 + 2 * t) * (1 - y ^ 2) := by
          have ht : 0 ≤ t := by positivity
          have : 2 * t * (8 / 9) ≤ 2 * t * (1 - y ^ 2) := by gcongr; linarith
          linarith
        have b4 := le_of_mul_le_mul_right b3 (by linarith)
        linarith
      have v2 : 65 / 100 * (1 + vv l A A + vv l B B) ≤ eW l A B := by
        have : (1 - 1 / 3) * (1 + vv l B B) ≤ (1 - y) * (1 + vv l B B) := by gcongr
        linarith
      have v3 : gW l A B ≤ 26 / 100 * Gl q l := by unfold gW; linarith
      have hT' : eW l A B * (2 * (1 + vv l A A + vv l B B) - eW l A B) ≤ tW l A B := by
        unfold eW tW; nlinarith [sq_nonneg (vv l B A - vv l A B)]
      have hUV := bB_lt hg
      -- `E j ≤ 1 + h`
      have hEj : En q j ≤ 1 + Gl q l := by
        have hw := wj_spec (q := q) (l := l) (j := j) (by omega) (c := ⟨0, by omega⟩) (d := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
        have h4 := (hw.1.values hq2 (B := fun _ => ⟨0, by omega⟩) (fun _ _ => rfl) (by omega)).2.1
        have h5 := vv_nonneg l (fun _ => (⟨0, by omega⟩ : Fin q)) (ext0 (wj l j ⟨0, by omega⟩ ⟨1, by omega⟩))
        rw [h4] at h5; linarith
      have key := gap_three (x := x) (S := 1 + vv l A A + vv l B B) (E' := En q j) hg (by linarith) v3 (by linarith) (by linarith) v2 a3 hT' a2
        E1 hEj hx0
      rw [← hX] at key
      have h6 := conv k hk.le
      have h7 : η / Real.sqrt x ≤ 2 / 100 * (k / 2 / Real.sqrt x) := by
        rw [show 2 / 100 * (k / 2 / Real.sqrt x) = k / 100 / Real.sqrt x by ring]; gcongr
      have h8 : 0 < k / Real.sqrt X := by positivity
      rw [Ga]; linarith

/-! ### The pairs that use the whole alphabet -/

open LittFixed in
theorem covers_const {A B : Fin l → Fin q} (h : Covers A B) {c : Fin q} (hB : ∀ i, B i = c) : ∀ x, x ≠ c → ∃ i, A i = x := fun x hx => by
  rcases h x with h | ⟨i, hi⟩
  · exact h
  · exact absurd (hi.symm.trans (hB i)) hx

/-- The other letters need `q - 1` places. -/
theorem cls_covers {A : Fin l → Fin q} {c : Fin q} (h : ∀ x, x ≠ c → ∃ i, A i = x) {i : ℕ} (hA : Cls l i (ext0 A) c) :
    q ≤ i + 2 ∧ (q = i + 2 → Wn l i (ext0 A) c) := by
  classical
  -- the places after the common part
  have hsub : ∀ S : Finset (Fin l), (∀ k : Fin l, k ∉ S → A k = c) → q ≤ S.card + 1 := by
    intro S hS
    have h1 : Finset.univ.erase c ⊆ S.image A := fun x hx => by
      obtain ⟨k, hk⟩ := h x (Finset.ne_of_mem_erase hx)
      refine Finset.mem_image.2 ⟨k, ?_, hk⟩
      by_contra h2; exact Finset.ne_of_mem_erase hx (hk.symm.trans (hS k h2))
    have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hil := hA.1
  have hcard : (Finset.univ.filter fun k : Fin l => l - i - 1 ≤ k.val).card = i + 1 := by
    have : (Finset.univ.filter fun k : Fin l => l - i - 1 ≤ k.val).map Fin.valEmbedding = Finset.Ico (l - i - 1) l := by
      ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ico]
      exact ⟨fun ⟨a, h1, h2⟩ => by have := a.2; omega, fun h => ⟨⟨k, h.2⟩, h.1, rfl⟩⟩
    rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]; omega
  have hout : ∀ k : Fin l, ¬ (l - i - 1 ≤ k.val) → A k = c := fun k hk => by
    have := hA.2.1 k (by omega); rwa [ext0_apply _ k.2] at this
  constructor
  · have := hsub (Finset.univ.filter fun k : Fin l => l - i - 1 ≤ k.val) fun k hk => hout k (by simpa using hk)
    rw [hcard] at this; omega
  · intro hq
    refine ⟨hA, fun hc => ?_⟩
    have hl : l - 1 < l := by omega
    rw [ext0_apply _ hl] at hc
    have := hsub ((Finset.univ.filter fun k : Fin l => l - i - 1 ≤ k.val).erase ⟨l - 1, hl⟩) fun k hk => by
      by_cases h1 : k = ⟨l - 1, hl⟩
      · rw [h1]; exact hc
      · exact hout k fun h2 => hk (Finset.mem_erase.2 ⟨h1, by simpa using h2⟩)
    rw [Finset.card_erase_of_mem (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega), hcard] at this
    omega

theorem period_covers {A : Fin l → Fin q} {c : Fin q} (h : ∀ x, x ≠ c → ∃ i, A i = x) {p : ℕ} (hp : MinPeriod l (ext0 A) p) : q ≤ p + 1 := by
  classical
  have h0 := hp.1
  have hmod : ∀ k, ∀ h : k < l, ext0 A k = ext0 A (k % p) := fun k hk => by
    have := shift_mul hp.2.1 (k / p) (k % p) (by rw [Nat.mod_add_div]; exact hk)
    rwa [Nat.mod_add_div] at this
  have h1 : Finset.univ.erase c ⊆ (Finset.range p).image (ext0 A) := fun x hx => by
    obtain ⟨k, hk⟩ := h x (Finset.ne_of_mem_erase hx)
    exact Finset.mem_image.2 ⟨k % p, Finset.mem_range.2 (Nat.mod_lt _ h0), by rw [← hmod k k.2, ext0_apply _ k.2]; exact hk⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin, Finset.card_range] at h2
  omega

end LittExact
