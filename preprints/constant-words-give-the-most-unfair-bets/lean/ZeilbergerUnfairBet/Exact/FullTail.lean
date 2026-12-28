import ZeilbergerUnfairBet.Exact.Phase2

/-!
# The pairs that use the whole alphabet, after the crossing
-/

open Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ}

set_option maxHeartbeats 1000000 in
/-- The pairs with a constant word, no word of the classes `0, …, j` and no period `1, …, j`. -/
theorem rival_const (hq : 2 ≤ q) {j : ℕ} (hj : 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) : ∃ θ, 0 < θ ∧ θ < 1 ∧ ∀ᶠ l in atTop, ∀ A B : ℕ → Fin q, 0 < gW l A B → ∀ c,
    (∀ i < l, B i = c) → (∀ i ≤ j, ¬ Cls l i A c ∧ ¬ Cls l i (rv l A) c) → (∀ p ≤ j, ¬ MinPeriod l A p) →
      (∃ ρ, En q (j + 1) - δ ≤ ρ ∧ ∀ x, 0 < x → Ga l A B x ≤ gap (Gl q l) (1 + Gl q l) (x * ρ)) ∨
        ∀ x, 0 < x → Ga l A B x ≤ θ * gap (Gl q l) (1 + Gl q l) (x * En q j) := by
  have hG := Gq_pos hq
  have hG1 := Gq_le hq
  obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one (show 0 < min δ 1 / 100 by positivity) (show (1:ℝ) / 2 < 1 by norm_num)
  set K := max K0 (j + 2)
  have hKp : ((1:ℝ) / 2) ^ K ≤ min δ 1 / 100 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)).trans hK0.le
  have hKj : j + 2 ≤ K := le_max_right _ _
  -- a general bound with a constant word
  have gen : ∀ l, 0 < Gl q l → ∀ A B : ℕ → Fin q, ∀ c, (∀ i < l, B i = c) → 0 ≤ eW l A B → ∀ x, 0 < x →
      Ga l A B x ≤ gap (Gl q l) (1 + Gl q l) (x * ((1 + Gl q l) ^ 2 * eW l A B / tW l A B)) := by
    intro l hh0 A B c hB hE x hx
    have hh1 := Gl_lt_one hq l
    have hU0 := vv_nonneg l A A
    obtain ⟨t1, t2⟩ := tW_const hq hB (A := A)
    have hUh : vv l A A ≤ Gl q l := vv_le l A A
    have hgW : gW l A B = Gl q l - vv l A A := by rw [gW, vv_const hB]
    have key := gap_const hU0 hUh hh0 hh1 t1 t2 hE hx.le
    rw [← hgW] at key
    refine key.trans ?_
    have hz : 0 ≤ gap (Gl q l) (1 + Gl q l) (x * ((1 + Gl q l) ^ 2 * eW l A B / tW l A B)) :=
      gap_nonneg hh0.le hh1 (mul_nonneg hx.le (div_nonneg (by positivity) (le_trans (by positivity) t1)))
    refine mul_le_of_le_one_left hz ?_
    have : 0 ≤ vv l A A * Gl q l / (1 + Gl q l) * (1 - vv l A A / 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  -- a lower bound of the scale
  have scale : ∀ l, ∀ A B : ℕ → Fin q, ∀ c, (∀ i < l, B i = c) → ∀ E, 0 ≤ E → E ≤ 2 → E ≤ eW l A B → vv l A A ≤ 1 →
      E - 4 * vv l A A ≤ (1 + Gl q l) ^ 2 * eW l A B / tW l A B := by
    intro l A B c hB E hE0 hE2 hE hU1
    have hU0 := vv_nonneg l A A
    have hh0 : 0 ≤ Gl q l := by have := vv_nonneg l B B; rwa [vv_const hB] at this
    obtain ⟨t1, t2⟩ := tW_const hq hB (A := A)
    have ht : 0 < tW l A B := lt_of_lt_of_le (by positivity) t1
    rw [le_div_iff₀ ht]
    set U := vv l A A
    set h := Gl q l
    have h1 : (1 - 2 * U) * (1 + h + U) ^ 2 ≤ (1 + h) ^ 2 := by nlinarith [mul_nonneg hU0 hh0, mul_nonneg hU0 hU0, mul_nonneg (mul_nonneg hU0 hU0) hU0, mul_nonneg (mul_nonneg hU0 hh0) hh0, mul_nonneg (mul_nonneg hU0 hU0) hh0]
    rcases le_total (E - 4 * U) 0 with h2 | h2
    · exact (mul_nonpos_of_nonpos_of_nonneg h2 ht.le).trans (by have := hE0.trans hE; positivity)
    · calc (E - 4 * U) * tW l A B ≤ (E - 4 * U) * (1 + h + U) ^ 2 := by gcongr
        _ ≤ E * ((1 - 2 * U) * (1 + h + U) ^ 2) := by
            have : 0 ≤ (1 + h + U) ^ 2 := by positivity
            nlinarith [mul_nonneg hU0 this, mul_nonneg (mul_nonneg hU0 this) (by linarith : 0 ≤ 2 - E)]
        _ ≤ E * (1 + h) ^ 2 := by gcongr
        _ ≤ (1 + h) ^ 2 * eW l A B := by rw [mul_comm]; gcongr
  obtain ⟨θ0, a1, a2, hper0⟩ := far_period hq (show 2 ≤ j + 1 by omega)
  have hper : ∀ᶠ l in atTop, ∀ p ∈ Finset.range (K + 1), 2 ≤ p → ∀ A B : ℕ → Fin q, ∀ c, (∀ i < l, B i = c) → (∃ i < l, A i ≠ c) → MinPeriod l A p →
      ∀ x, 0 < x → Ga l A B x ≤ gap (Gl q l) (1 + Gl q l) (x * En q (p - 1)) := by
    refine (Finset.eventually_all _).2 fun p _ => ?_
    by_cases hp : 2 ≤ p
    · obtain ⟨d, d1, d2, hd⟩ := far_period hq hp
      filter_upwards [hd] with l hd _ A B c hB hA hp' x hx
      refine (hd A B c hB hA hp' x hx).trans (mul_le_of_le_one_left ?_ (by linarith))
      have hh0 : 0 ≤ Gl q l := by have := vv_nonneg l B B; rwa [vv_const hB] at this
      exact gap_nonneg hh0 (Gl_lt_one hq l) (by have := En_one_le hq (p - 1); positivity)
    · exact Eventually.of_forall fun l h => absurd h hp
  set δ' := min δ 1 with hδ'
  have d1 : δ' ≤ δ := min_le_left _ _
  have d2 : δ' ≤ 1 := min_le_right _ _
  have d0 : 0 < δ' := lt_min hδ one_pos
  refine ⟨1 - θ0, by linarith, by linarith, ?_⟩
  filter_upwards [hper0, hper, (Metric.tendsto_nhds.1 (Gl_tendsto' hq)) (δ' / 100) (by positivity),
    (half_pow_tendsto K).eventually (ge_mem_nhds (show 0 < δ' / 100 by positivity)), eventually_gt_atTop (2 * K + 2)] with l hper0 hper h1 h2 h3 A B hg c hB hc1 hc2
  rw [Real.dist_eq] at h1
  have h1' := (abs_lt.1 h1).1
  have hU0 := vv_nonneg l A A
  have hUh : vv l A A ≤ Gl q l := vv_le l A A
  have hh1 := Gl_lt_one hq l
  have hh0 : 0 < Gl q l := by rw [← vv_const (l := l) hB]; exact hU0.trans_lt (bB_lt hg)
  have hA : ∃ i < l, A i ≠ c := by
    by_contra hc
    push Not at hc
    have : vv l A A = vv l B B := by rw [vv_const hc, vv_const hB]
    have := bB_lt hg; linarith
  -- one of the classes
  have cls : ∀ A B : ℕ → Fin q, (∀ i < l, B i = c) → ∀ i < K, j < i → Cls l i A c →
      ∃ ρ, En q (j + 1) - δ ≤ ρ ∧ ∀ x, 0 < x → Ga l A B x ≤ gap (Gl q l) (1 + Gl q l) (x * ρ) := by
    intro A B hB i hi hji hA
    obtain ⟨v1, v2, v3, v4⟩ := hA.values hq hB (by omega)
    have eA : eW l A B = En q i := by rw [eW, v1, v2, v3]; ring
    obtain ⟨E1, E2⟩ := En_bd hq i
    have h4 : vv l A A ≤ δ' / 100 := v4.trans (le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) h2)
    refine ⟨_, ?_, gen l hh0 A B c hB (by rw [eA]; linarith)⟩
    have := scale l A B c hB (En q i) (by linarith) E2 eA.ge (by linarith)
    have h5 : En q (j + 1) ≤ En q i := (En_strictMono hq).monotone (by omega)
    linarith
  by_cases s1 : ∃ s, 0 < s ∧ s < l ∧ s ≤ K ∧ Shift l B A s
  · obtain ⟨s, s0, s1, s2, s3⟩ := s1
    obtain ⟨i, hi, hc⟩ := Cls.exists s1 hA ((shift_BA hB s).1 s3)
    refine Or.inl (cls A B hB i (by omega) ?_ hc)
    by_contra h; exact (hc1 i (by omega)).1 hc
  by_cases s2 : ∃ s, 0 < s ∧ s < l ∧ s ≤ K ∧ Shift l A B s
  · obtain ⟨s, s0, s1, s2, s3⟩ := s2
    have hB' : ∀ i < l, rv l B i = c := fun i hi => hB _ (by omega)
    have hA' : ∃ i < l, rv l A i ≠ c := by
      obtain ⟨i, hi, h⟩ := hA
      exact ⟨l - 1 - i, by omega, by rw [rv, show l - 1 - (l - 1 - i) = i by omega]; exact h⟩
    obtain ⟨i, hi, hc⟩ := Cls.exists s1 hA' ((shift_BA hB' s).1 ((shift_rv B A s).2 s3))
    obtain ⟨ρ, r1, r2⟩ := cls (rv l A) (rv l B) hB' i (by omega) (by by_contra h; exact (hc1 i (by omega)).2 hc) hc
    exact Or.inl ⟨ρ, r1, fun x hx => by have := r2 x hx; rwa [Ga_rv] at this⟩
  by_cases s3 : ∃ s, 0 < s ∧ s < l ∧ s ≤ K ∧ Shift l A A s
  · obtain ⟨s, s0, s1, s2, s3⟩ := s3
    obtain ⟨p, hp, hp'⟩ := exists_minPeriod s0 s3
    have hpj : j < p := by by_contra h; exact hc2 p (by omega) hp'
    rcases Nat.lt_or_ge (j + 1) p with h | h
    · refine Or.inl ⟨En q (p - 1), ?_, hper p (Finset.mem_range.2 (by omega)) (by omega) A B c hB hA hp'⟩
      have h5 : En q (j + 1) ≤ En q (p - 1) := (En_strictMono hq).monotone (by omega)
      linarith
    · obtain rfl : p = j + 1 := by omega
      exact Or.inr (hper0 A B c hB hA hp')
  · push Not at s1 s2 s3
    have key : ∀ u v : ℕ → Fin q, (∀ s, 0 < s → s < l → s ≤ K → ¬ Shift l u v s) → vv l u v ≤ δ' / 100 := fun u v h =>
      (vv_le_tail hq fun s a b d => by by_contra hc; exact h s a b (by omega) d).trans hKp
    have v1 := key _ _ s1
    have v2 := key _ _ s2
    have v3 := key _ _ s3
    have eE : 1 + Gl q l - vv l B A - vv l A B ≤ eW l A B := by rw [eW, vv_const hB]; linarith
    have h5 := En_lt_top hq (j + 1)
    obtain ⟨E1, E2⟩ := En_bd hq (j + 1)
    refine Or.inl ⟨_, ?_, gen l hh0 A B c hB (by linarith [vv_le l B A, vv_le l A B])⟩
    have := scale l A B c hB (En q (j + 1) - δ' / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

end LittExact
