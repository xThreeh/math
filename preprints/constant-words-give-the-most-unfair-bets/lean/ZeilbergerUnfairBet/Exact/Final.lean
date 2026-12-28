import ZeilbergerUnfairBet.Exact.Full

/-!
# The exact threshold, the threshold for the whole alphabet, and the best bets before
-/

open Set Filter Topology

namespace LittExact

open LittThreshold LittFixed

variable {q : ℕ} [NeZero q] {l : ℕ}

theorem tq_tendsto (hq : 2 ≤ q) (j : ℕ) (r : ℝ) : Tendsto (fun l => (tq hq j l + r) * c0 q l) atTop (𝓝 (xq hq j)) := by
  have h1 := (c0_pow_tendsto hq 1).const_mul (aq hq j)
  have h2 := (c0_pow_tendsto hq 0).const_mul (bq hq j + r - 4 * aq hq j)
  have h3 := (h1.add h2).const_add (xq hq j)
  rw [mul_zero, mul_zero, add_zero, add_zero] at h3
  refine h3.congr fun l => ?_
  have := q_c0 (q := q) l
  rw [tq, pow_zero, pow_one]
  linear_combination -(xq hq j) * this

/-- The conjectured pairs are the best class `0`. -/
theorem best_zero (hl : 0 < l) (A B : Fin l → Fin q) : Best 0 A B ↔ LittPair A B := by
  constructor
  · rintro ⟨c, hB, h | h⟩
    · refine ⟨c, A ⟨l - 1, by omega⟩, fun h1 => h.2 (by rw [ext0_apply _ (by omega)]; exact h1.symm), hB, Or.inr fun i => ?_⟩
      split_ifs with h1
      · congr 1; ext; simp only; omega
      · have := h.1.2.1 i (by have := i.2; omega)
        rwa [ext0_apply _ i.2] at this
    · refine ⟨c, A ⟨0, hl⟩, fun h1 => h.2 ?_, hB, Or.inl fun i => ?_⟩
      · rw [ext0_rev A (by omega), rv, ext0_apply _ (by omega), h1]; congr 1; ext; simp only; omega
      split_ifs with h1
      · congr 1; ext; simp only; omega
      · have := h.1.2.1 (l - 1 - i) (by have := i.2; omega)
        rw [ext0_rev A (by omega), rv, ext0_apply _ (by omega)] at this
        rw [← this]; congr 1; ext; simp only; have := i.2; omega
  · rintro ⟨c, d, hcd, hB, h | h⟩
    · refine ⟨c, hB, Or.inr ⟨⟨hl, fun k hk => ?_, ?_⟩, ?_⟩⟩
      · rw [ext0_rev A (by omega), rv, ext0_apply _ (by omega), h, if_neg (by simp only; omega)]
      · rw [ext0_rev A (by omega), rv, ext0_apply _ (by omega), h, if_pos (by simp only; omega)]; exact hcd.symm
      · rw [ext0_rev A (by omega), rv, ext0_apply _ (by omega), h, if_pos (by simp only; omega)]; exact hcd.symm
    · refine ⟨c, hB, Or.inl ⟨⟨hl, fun k hk => ?_, ?_⟩, ?_⟩⟩
      · rw [ext0_apply _ (by omega), h, if_neg (by simp only; omega)]
      · rw [ext0_apply _ (by omega), h, if_pos (by simp only; omega)]; exact hcd.symm
      · rw [ext0_apply _ (by omega), h, if_pos (by simp only; omega)]; exact hcd.symm

theorem en_one (hq : 2 ≤ q) : En q 1 = 1 + (q:ℝ)⁻¹ := by rw [En_succ, En_zero]; simp

/-- After the last crossing the conjectured bets are the best ones, for all the times. -/
theorem after_last (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) : ∀ᶠ l in atTop, ∀ n : ℕ, tq hq 0 l + η ≤ n →
    ∀ A B : Fin l → Fin q, MostUnfair n A B ↔ Best 0 A B ∨ Best 0 B A := by
  have hx := xq_anti hq 0
  have hthr := xq_isThr hq 0
  rw [En_zero, div_one, one_mul, en_one hq] at hthr
  have h1 := around (α := (xq hq 1 + xq hq 0) / 2) (β := xq hq 0 + 1) hq 0 hη (by simpa using (by linarith : xq hq 1 < (xq hq 1 + xq hq 0) / 2)) (Or.inl rfl)
  filter_upwards [h1, upper hq hthr one_pos, (tq_tendsto hq 0 η).eventually (lt_mem_nhds (show (xq hq 1 + xq hq 0) / 2 < xq hq 0 by linarith)),
    eventually_gt_atTop 0] with l h1 h2 h3 hl n hn A B
  have hc := c0_pos (q := q) (l := l)
  have h4 : (tq hq 0 l + η) * c0 q l ≤ n * c0 q l := by gcongr
  rcases le_total (n * c0 q l) (xq hq 0 + 1) with h | h
  · exact (h1 n (by linarith) h).1 hn A B
  · have h5 := h2 n (by
      have := q_c0 (q := q) l
      have h6 : (n:ℝ) = n * c0 q l * q ^ l := by rw [mul_assoc, mul_comm (c0 q l), this, mul_one]
      rw [h6]; gcongr) n le_rfl A B
    rw [h5, best_zero hl, best_zero hl]

/-- Between two crossings the best bets are the ones of one class. -/
theorem between (hq : 2 ≤ q) (j : ℕ) {η : ℝ} (hη : 0 < η) : ∀ᶠ l in atTop, ∀ n : ℕ, tq hq (j + 1) l + η ≤ n → n ≤ tq hq j l - η →
    ∀ A B : Fin l → Fin q, MostUnfair n A B ↔ Best (j + 1) A B ∨ Best (j + 1) B A := by
  have x1 := xq_anti hq j
  have x2 := xq_anti hq (j + 1)
  set a := (xq hq (j + 2) + xq hq (j + 1)) / 2 with ha
  set b := (xq hq (j + 1) + xq hq j) / 2 with hb
  obtain ⟨d, hd1, hd2⟩ : ∃ d, xq hq j < d ∧ (j = 0 ∨ d < xq hq (j - 1)) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exact ⟨xq hq j + 1, by linarith, Or.inl h⟩
    · have := xq_anti hq (j - 1)
      rw [Nat.sub_add_cancel h] at this
      exact ⟨(xq hq j + xq hq (j - 1)) / 2, by linarith, Or.inr (by linarith)⟩
  have h1 := around (α := a) (β := b) hq (j + 1) hη (by rw [ha]; linarith) (Or.inr (by rw [Nat.add_sub_cancel, hb]; linarith))
  have h2 := around (α := b) (β := d) hq j hη (by rw [hb]; linarith) hd2
  filter_upwards [h1, h2, (tq_tendsto hq (j + 1) η).eventually (lt_mem_nhds (show a < xq hq (j + 1) by rw [ha]; linarith)),
    (tq_tendsto hq j (-η)).eventually (gt_mem_nhds hd1)] with l h1 h2 h3 h4 n hn hn' A B
  have hc := c0_pos (q := q) (l := l)
  have h5 : (tq hq (j + 1) l + η) * c0 q l ≤ n * c0 q l := by gcongr
  have h6 : n * c0 q l ≤ (tq hq j l + -η) * c0 q l := by gcongr; linarith
  rcases le_total (n * c0 q l) b with h | h
  · exact (h1 n (by linarith) h).1 hn A B
  · exact (h2 n h (by linarith)).2 hn' A B

theorem best_disjoint {i j : ℕ} (hij : i < j) (hjl : 2 * j < l) {A B : Fin l → Fin q} (h : Best i A B) (h' : Best j A B) : False := by
  obtain ⟨c, hB, h⟩ := h
  obtain ⟨c', hB', h'⟩ := h'
  have hl : 0 < l := by omega
  obtain rfl : c = c' := (hB ⟨0, hl⟩).symm.trans (hB' ⟨0, hl⟩)
  have r : ∀ k, k < l → ext0 (A ∘ Fin.rev) k = ext0 A (l - 1 - k) := fun k hk => ext0_rev A hk
  rcases h with h | h <;> rcases h' with h' | h'
  · exact h'.1.2.2 (h.1.2.1 _ (by omega))
  · have := h.1.2.1 0 (by omega)
    exact h'.2 (by rw [r _ (by omega), show l - 1 - (l - 1) = 0 by omega]; exact this)
  · have := h.1.2.1 0 (by omega)
    rw [r _ hl] at this; exact h'.2 this
  · exact h'.1.2.2 (h.1.2.1 _ (by omega))

theorem best_swap_false {i j : ℕ} {A B : Fin l → Fin q} (hl2 : 2 ≤ l) (hi : 2 * i < l) (hj : 2 * j < l) (h : Best i A B) (h' : Best j B A) : False := by
  obtain ⟨c, hB, h⟩ := h
  obtain ⟨c', hA, h'⟩ := h'
  have hl : 0 < l := by omega
  have hA' := const_ext hA
  have hr : ∀ k < l, ext0 (A ∘ Fin.rev) k = c' := fun k hk => by rw [ext0_rev A hk, rv, hA' _ (by omega)]
  rcases h with h | h
  · have h1 := h.1.2.1 0 (by omega)
    rw [hA' _ hl] at h1
    exact h.2 (by rw [hA' _ (by omega)]; exact h1)
  · have h1 := h.1.2.1 0 (by omega)
    rw [hr _ hl] at h1
    exact h.2 (by rw [hr _ (by omega)]; exact h1)

/-- **The exact threshold.** -/
theorem n0_exact (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) : ∀ᶠ l in atTop, tq hq 0 l - η < n0 q l ∧ (n0 q l : ℝ) < tq hq 0 l + η + 1 := by
  have hx := xq_anti hq 0
  have hx1 := (xq_spec hq 1).1
  have hb := around (α := (xq hq 1 + xq hq 0) / 2) (β := xq hq 0 + 1) hq 0 hη (by simpa using (by linarith : xq hq 1 < (xq hq 1 + xq hq 0) / 2)) (Or.inl rfl)
  filter_upwards [after_last hq hη, hb, (tq_tendsto hq 0 (-η - 1)).eventually (lt_mem_nhds (show (xq hq 1 + xq hq 0) / 2 < xq hq 0 by linarith)),
    (tq_tendsto hq 0 (-η)).eventually (gt_mem_nhds (show xq hq 0 < xq hq 0 + 1 by linarith)), eventually_gt_atTop 2] with l h1 h2 h3 h4 hl
  have hc := c0_pos (q := q) (l := l)
  have hset : ∀ n : ℕ, tq hq 0 l + η ≤ n → settled q l n := fun n hn m hm A B => by
    have hmn : (n:ℝ) ≤ m := by exact_mod_cast hm
    rw [h1 m (by linarith) A B, best_zero (by omega), best_zero (by omega)]
  have ht : 0 < tq hq 0 l + (-η - 1) := by
    by_contra h
    have : (tq hq 0 l + (-η - 1)) * c0 q l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hc.le
    linarith
  have hc1 := Nat.le_ceil (tq hq 0 l + η)
  have hmem : settled q l (n0 q l) := Nat.sInf_mem (s := {n | settled q l n}) ⟨_, hset _ hc1⟩
  constructor
  · by_contra h
    push Not at h
    set m := ⌊tq hq 0 l - η⌋₊ with hm
    have m1 : (m:ℝ) ≤ tq hq 0 l - η := Nat.floor_le (by linarith)
    have m2 : tq hq 0 l - η < m + 1 := Nat.lt_floor_add_one _
    have m3 : n0 q l ≤ m := Nat.le_floor h
    have m4 : (tq hq 0 l + (-η - 1)) * c0 q l ≤ m * c0 q l := by gcongr; linarith
    have m5 : m * c0 q l ≤ (tq hq 0 l + -η) * c0 q l := by gcongr; linarith
    obtain ⟨A, B, hAB⟩ := best_exists (q := q) hq (show 0 < l by omega)
    have s1 := (hmem m m3 A B).2 (Or.inl ((best_zero (by omega) A B).1 hAB))
    rcases ((h2 m (by linarith) (by linarith)).2 m1 A B).1 s1 with h5 | h5
    · exact best_disjoint (show 0 < 0 + 1 by omega) (by omega) hAB h5
    · exact best_swap_false (by omega) (by omega) (by omega) hAB h5
  · have := Nat.sInf_le (s := {n | settled q l n}) (hset _ hc1)
    have h5 : (n0 q l : ℝ) ≤ ⌈tq hq 0 l + η⌉₊ := by exact_mod_cast this
    exact h5.trans_lt (Nat.ceil_lt_add_one (by linarith))

end LittExact
