import ZeilbergerUnfairBet.Exact.Final

/-!
# The exact threshold for the bets that use the whole alphabet
-/

open Set Filter Topology

namespace LittExact

open LittThreshold LittFixed

variable {q : ℕ} [NeZero q] {l : ℕ}

/-- A best word of the class `j ≥ q - 2` that has all the letters but `0`. -/
def wcov (q l j : ℕ) (hq : 2 ≤ q) (hl : q ≤ l) : Fin l → Fin q := fun i =>
  if i.val + j + 1 < l then ⟨0, by omega⟩ else ⟨max 1 (i.val + q - l), by have := i.2; omega⟩

theorem wcov_spec (hq : 2 ≤ q) (hl : q ≤ l) {j : ℕ} (hj : q ≤ j + 2) (hjl : j < l) :
    Best j (wcov q l j hq hl) (fun _ => (⟨0, by omega⟩ : Fin q)) ∧ Covers (wcov q l j hq hl) (fun _ => (⟨0, by omega⟩ : Fin q)) := by
  have hne : ∀ k (hk : k < l), ¬ k + j + 1 < l → ext0 (wcov q l j hq hl) k ≠ ⟨0, by omega⟩ := fun k hk h => by
    rw [ext0_apply _ hk, wcov, if_neg h]; simp only [ne_eq, Fin.mk.injEq]; omega
  refine ⟨⟨⟨0, by omega⟩, fun _ => rfl, Or.inl ⟨⟨hjl, fun k hk => ?_, hne _ (by omega) (by omega)⟩, hne _ (by omega) (by omega)⟩⟩, fun x => ?_⟩
  · rw [ext0_apply _ (by omega), wcov, if_pos hk]
  · by_cases hx : x.val = 0
    · exact Or.inr ⟨⟨0, by omega⟩, by ext; exact hx.symm⟩
    · have hxq := x.2
      refine Or.inl ⟨⟨l + x.val - q, by omega⟩, ?_⟩
      rw [wcov, if_neg (by simp only; omega)]
      ext; simp only; omega

/-- If the best class has a pair that uses the whole alphabet, then its pairs of this kind are the best ones. -/
theorem full_of {n j : ℕ} (h : ∀ A B : Fin l → Fin q, MostUnfair n A B ↔ Best j A B ∨ Best j B A) {C D : Fin l → Fin q} (hCD : Best j C D)
    (hc : Covers C D) (A B : Fin l → Fin q) : MostUnfairFull n A B ↔ Covers A B ∧ (Best j A B ∨ Best j B A) := by
  have hm := (h C D).2 (Or.inl hCD)
  constructor
  · rintro ⟨hne, hcov, h1⟩
    exact ⟨hcov, (h A B).1 ⟨hne, fun A' B' h' => (hm.2 A' B' h').trans (h1 C D hCD.ne hc)⟩⟩
  · rintro ⟨hcov, h1⟩
    have h2 := (h A B).2 h1
    exact ⟨h2.1, hcov, fun A' B' h' _ => h2.2 A' B' h'⟩

theorem covers_swap {A B : Fin l → Fin q} (h : Covers A B) : Covers B A := fun x => (h x).symm

theorem covers_rev {A B : Fin l → Fin q} (h : Covers A B) : Covers (A ∘ Fin.rev) (B ∘ Fin.rev) := fun x => by
  rcases h x with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨Fin.rev i, by simp [hi]⟩
  · exact Or.inr ⟨Fin.rev i, by simp [hi]⟩

set_option maxHeartbeats 1000000 in
/-- The late times for three letters or more. -/
theorem full_late (hq : 3 ≤ q) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ l in atTop, ∀ n : ℕ, xq (show 2 ≤ q by omega) (q - 2) + κ ≤ n * c0 q l →
    ∀ A B : Fin l → Fin q, MostUnfairFull n A B ↔ Covers A B ∧ (Best (q - 2) A B ∨ Best (q - 2) B A) := by
  have hq2 : 2 ≤ q := by omega
  set j := q - 2 with hj
  obtain ⟨η, hη, hriv⟩ := rival_full hq (show 1 ≤ j by omega) hκ
  set x0 := xq hq2 j
  have hx00 : 0 < x0 := (xq_spec hq2 j).1
  have hs0 : 0 < Real.sqrt (x0 + κ) := Real.sqrt_pos.2 (by linarith)
  have hsm := (c0_mul_tendsto hq2).eventually (gt_mem_nhds (show (0:ℝ) < η * Real.sqrt (x0 + κ) / (2 * 10 ^ 31) by positivity))
  filter_upwards [hriv, large_ev hq2, eventually_ge_atTop (2 * q + 6), hsm] with l h1 hl hlq hsm m hx
  have hc : 0 < c0 q l := c0_pos
  set x := m * c0 q l with hxd
  have hx' : 0 < x := by linarith
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [hxd, h] at hx'; simp at hx'
    · exact h
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx'
  have herr : 2 * (10 ^ 31 * (l + 4) / m) < η / Real.sqrt x := by
    rw [lt_div_iff₀ (by positivity)] at hsm
    have e1 : 2 * (10 ^ 31 * ((l:ℝ) + 4) / m) = c0 q l * (l + 4) * (2 * 10 ^ 31) / x := by rw [hxd]; field_simp
    rw [e1, div_lt_div_iff₀ hx' hsx]
    have h3 : Real.sqrt (x0 + κ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    have h4 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx'.le
    calc _ < η * Real.sqrt (x0 + κ) * Real.sqrt x := by gcongr
      _ ≤ η * Real.sqrt x * Real.sqrt x := by gcongr
      _ = _ := by rw [mul_assoc, h4]
  obtain ⟨hC1, hC2⟩ := wcov_spec (l := l) hq2 (by omega) (show q ≤ j + 2 by omega) (by omega)
  set C := wcov q l j hq2 (by omega)
  set D : Fin l → Fin q := fun _ => ⟨0, by omega⟩
  -- the value of the best class
  have hlow : gap (Gl q l) (1 + Gl q l) (x * En q j) - 10 ^ 31 * (l + 4) / m ≤ |bias m C D| := by
    obtain ⟨A', c, hw, hB, e⟩ := hC1.reduce m
    obtain ⟨g, t, ee, -, -⟩ := hw.kk hq2 (const_ext hB) (by omega)
    have hh0 : 0 ≤ Gl q l := by have := vv_nonneg l (ext0 D) (ext0 D); rwa [vv_const (const_ext hB)] at this
    have h2 := delta_gap hq2 hl (ne_iff.1 (hw.ne hB)) (by rw [ee]; linarith [En_one_le hq2 j]) (by rw [g]; exact hh0) hm0
    rw [g, t, ee, Real.sqrt_sq (by linarith), ← mul_assoc, ← hxd] at h2
    rw [e, abs_bias (by omega)]
    have h3 : gap (Gl q l) (1 + Gl q l) (x * En q j) ≤ ‖(gap (Gl q l) (1 + Gl q l) (x * En q j) : ℂ)‖ := by
      rw [Complex.norm_real]; exact le_abs_self _
    have h4 := norm_sub_norm_le (gap (Gl q l) (1 + Gl q l) (x * En q j) : ℂ) (dlt l (ext0 A') (ext0 D) m)
    rw [norm_sub_rev] at h4
    linarith
  have hCpos : 0 ≤ |bias m C D| := abs_nonneg _
  have key : ∀ A B : Fin l → Fin q, A ≠ B → Covers A B → ¬ Best j A B → 0 < gW l (ext0 A) (ext0 B) → |bias m A B| < |bias m C D| := by
    intro A B hne hcov hn hg
    have h5 := h1 _ _ (ne_iff.1 hne) hg (fun c hB => by
      have hB' : ∀ i, B i = c := fun i => by have := hB i i.2; rwa [ext0_apply _ i.2] at this
      have hcA := covers_const hcov hB'
      have hcR : ∀ x, x ≠ c → ∃ i, (A ∘ Fin.rev) i = x := fun x hx => by
        obtain ⟨i, hi⟩ := hcA x hx; exact ⟨Fin.rev i, by simp [hi]⟩
      refine ⟨fun i hi => ⟨fun h => ?_, fun h => ?_⟩, fun p hp h => ?_⟩
      · obtain ⟨a1, a2⟩ := cls_covers hcA h
        obtain rfl : i = j := by omega
        exact hn ⟨c, hB', Or.inl (a2 (by omega))⟩
      · have h' : Cls l i (ext0 (A ∘ Fin.rev)) c := h.congr fun k hk => (ext0_rev A hk).symm
        obtain ⟨a1, a2⟩ := cls_covers hcR h'
        obtain rfl : i = j := by omega
        exact hn ⟨c, hB', Or.inr (a2 (by omega))⟩
      · have := period_covers hcA h; omega) m hm0 hx
    rw [← hxd, ← abs_bias (by omega)] at h5
    linarith
  have hother : ∀ A B : Fin l → Fin q, A ≠ B → Covers A B → ¬ (Best j A B ∨ Best j B A) → |bias m A B| < |bias m C D| := by
    intro A B hne hcov hn
    push Not at hn
    rcases lt_trichotomy 0 (gW l (ext0 A) (ext0 B)) with h | h | h
    · exact key A B hne hcov hn.1 h
    · rw [abs_bias (by omega) A B, dlt_tie hq2 hl (ne_iff.1 hne) h.symm, norm_zero]
      have h9 : 0 ≤ gap (Gl q l) (1 + Gl q l) (x * En q j) := by
        have hh0 : 0 ≤ Gl q l := by have := vv_nonneg l (ext0 D) (ext0 D); rwa [vv_const (c := ⟨0, by omega⟩) (const_ext fun _ => rfl)] at this
        exact gap_nonneg hh0 (Gl_lt_one hq2 l) (by have := En_one_le hq2 j; positivity)
      -- a pair with a positive margin
      obtain ⟨κ1, hκ1, hκ2⟩ : ∃ z : ℝ, 0 < z ∧ z ≤ gap (Gl q l) (1 + Gl q l) (x * En q j) - 10 ^ 31 * (l + 4) / m := by
        obtain ⟨hE1, hE2⟩ := wcov_spec (l := l) hq2 (by omega) (show q ≤ (j + 1) + 2 by omega) (by omega)
        have hg2 : 0 < gW l (ext0 (wcov q l (j + 1) hq2 (by omega))) (ext0 D) := by
          obtain ⟨c, hB, hw | hw⟩ := hE1
          · rw [(hw.kk hq2 (const_ext hB) (by omega)).1]
            have h7 := bB_lt (A := ext0 C) (B := ext0 D) (l := l)
            have := hw.1.values hq2 (const_ext hB) (by omega)
            have h8 := vv_nonneg l (ext0 D) (ext0 (wcov q l (j + 1) hq2 (by omega)))
            rw [this.2.1] at h8
            have := En_lt hq2 0
            have h9 : En q 1 ≤ En q (j + 1) := (En_strictMono hq2).monotone (by omega)
            rw [zero_add, En_zero] at this
            linarith
          · exfalso
            have h0 := hw.1.2.1 0 (by omega)
            rw [ext0_rev _ (by omega), rv, ext0_apply _ (by omega), wcov, if_neg (by simp only; omega)] at h0
            have hc0 : c = ⟨0, by omega⟩ := (hB ⟨0, by omega⟩).symm
            have h0' := congrArg Fin.val (h0.trans hc0)
            simp only at h0'; omega
        have h6 := key _ D hE1.ne hE2 (fun h => best_disjoint (show j < j + 1 by omega) (by omega) h hE1) hg2
        have h7 := h1 _ _ (ne_iff.1 hE1.ne) hg2 (fun c hB => by
          have hB' : ∀ i, D i = c := fun i => by have := hB i i.2; rwa [ext0_apply _ i.2] at this
          have hcA := covers_const hE2 hB'
          have hcR : ∀ x, x ≠ c → ∃ i, (wcov q l (j + 1) hq2 (by omega) ∘ Fin.rev) i = x := fun x hx => by
            obtain ⟨i, hi⟩ := hcA x hx; exact ⟨Fin.rev i, by simp [hi]⟩
          refine ⟨fun i hi => ⟨fun h => ?_, fun h => ?_⟩, fun p hp h => ?_⟩
          · obtain ⟨a1, a2⟩ := cls_covers hcA h
            obtain rfl : i = j := by omega
            exact best_disjoint (show j < j + 1 by omega) (by omega) ⟨c, hB', Or.inl (a2 (by omega))⟩ hE1
          · have h' : Cls l i (ext0 (wcov q l (j + 1) hq2 (by omega) ∘ Fin.rev)) c := h.congr fun k hk => (ext0_rev _ hk).symm
            obtain ⟨a1, a2⟩ := cls_covers hcR h'
            obtain rfl : i = j := by omega
            exact best_disjoint (show j < j + 1 by omega) (by omega) ⟨c, hB', Or.inr (a2 (by omega))⟩ hE1
          · have := period_covers hcA h; omega) m hm0 hx
        rw [← hxd] at h7
        have : 0 ≤ (10:ℝ) ^ 31 * (l + 4) / m := by positivity
        refine ⟨η / Real.sqrt x - 2 * (10 ^ 31 * (l + 4) / m), by linarith, ?_⟩
        linarith [norm_nonneg (dlt l (ext0 (wcov q l (j + 1) hq2 (by omega))) (ext0 D) m)]
      linarith
    · have := key B A hne.symm (covers_swap hcov) hn.2 (by unfold gW at *; linarith)
      rwa [bias_swap, abs_neg] at this
  have heq : ∀ A B : Fin l → Fin q, Best j A B ∨ Best j B A → |bias m A B| = |bias m C D| := by
    rintro A B (h | h)
    · rw [h.bias (by omega) hC1]
    · rw [← h.bias (by omega) hC1 m, bias_swap m A B, abs_neg]
  intro A B
  constructor
  · rintro ⟨hne, hcov, h⟩
    refine ⟨hcov, ?_⟩
    by_contra h'
    exact absurd (h C D hC1.ne hC2) (not_le.2 (hother A B hne hcov h'))
  · rintro ⟨hcov, h⟩
    refine ⟨by rcases h with h | h; exacts [h.ne, h.ne.symm], hcov, fun A' B' hne hcov' => ?_⟩
    rw [heq A B h]
    by_cases h' : Best j A' B' ∨ Best j B' A'
    · exact (heq A' B' h').le
    · exact (hother A' B' hne hcov' h').le

/-- After the crossing `q - 2` the best bets with the whole alphabet do not change. -/
theorem full_after (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) : ∀ᶠ l in atTop, ∀ n : ℕ, tq hq (q - 2) l + η ≤ n →
    ∀ A B : Fin l → Fin q, MostUnfairFull n A B ↔ Covers A B ∧ (Best (q - 2) A B ∨ Best (q - 2) B A) := by
  rcases Nat.lt_or_ge 2 q with hq3 | hq3
  · set j := q - 2 with hj
    have x1 := xq_anti hq j
    have x2 := xq_anti hq (j - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at x2
    set a := (xq hq (j + 1) + xq hq j) / 2 with ha
    set b := (xq hq j + xq hq (j - 1)) / 2 with hb
    have h1 := around (α := a) (β := b) hq j hη (by rw [ha]; linarith) (Or.inr (by rw [hb]; linarith))
    filter_upwards [h1, full_late (show 3 ≤ q by omega) (show 0 < b - xq hq j by rw [hb]; linarith),
      (tq_tendsto hq j η).eventually (lt_mem_nhds (show a < xq hq j by rw [ha]; linarith)), eventually_ge_atTop (q + 1)] with l h1 h2 h3 hl n hn
    have hc := c0_pos (q := q) (l := l)
    have h4 : (tq hq j l + η) * c0 q l ≤ n * c0 q l := by gcongr
    rcases le_total (n * c0 q l) b with h | h
    · obtain ⟨w1, w2⟩ := wcov_spec (l := l) hq (by omega) (show q ≤ j + 2 by omega) (by omega)
      exact full_of ((h1 n (by linarith) h).1 hn) w1 w2
    · exact h2 n (by linarith)
  · obtain rfl : q = 2 := by omega
    filter_upwards [after_last hq hη, eventually_ge_atTop 2] with l h1 hl n hn
    obtain ⟨w1, w2⟩ := wcov_spec (l := l) hq (by omega) (show 2 ≤ 0 + 2 by omega) (by omega)
    exact full_of (h1 n hn) w1 w2

/-- From `n` on, the best bets with the whole alphabet are the extremal ones, in any order, and no other. -/
def settledFull (q l n : ℕ) [NeZero q] : Prop := ∀ m, n ≤ m → ∀ A B : Fin l → Fin q, MostUnfairFull m A B ↔ Covers A B ∧ (Best (q - 2) A B ∨ Best (q - 2) B A)

/-- The threshold for the bets that use the whole alphabet. -/
noncomputable def nFull (q l : ℕ) [NeZero q] : ℕ := sInf {n | settledFull q l n}

/-- **The exact threshold for the whole alphabet.** -/
theorem nFull_exact (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) : ∀ᶠ l in atTop, (∃ n, settledFull q l n) ∧ tq hq (q - 2) l - η < nFull q l ∧
    (nFull q l : ℝ) < tq hq (q - 2) l + η + 1 := by
  set j := q - 2 with hj
  have hx := xq_anti hq j
  have hx1 := (xq_spec hq (j + 1)).1
  obtain ⟨d, hd1, hd2⟩ : ∃ d, xq hq j < d ∧ (j = 0 ∨ d < xq hq (j - 1)) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exact ⟨xq hq j + 1, by linarith, Or.inl h⟩
    · have := xq_anti hq (j - 1)
      rw [Nat.sub_add_cancel h] at this
      exact ⟨(xq hq j + xq hq (j - 1)) / 2, by linarith, Or.inr (by linarith)⟩
  have hb := around (α := (xq hq (j + 1) + xq hq j) / 2) (β := d) hq j hη (by linarith) hd2
  filter_upwards [full_after hq hη, hb, (tq_tendsto hq j (-η - 1)).eventually (lt_mem_nhds (show (xq hq (j + 1) + xq hq j) / 2 < xq hq j by linarith)),
    (tq_tendsto hq j (-η)).eventually (gt_mem_nhds hd1), eventually_gt_atTop (2 * q + 2)] with l h1 h2 h3 h4 hl
  have hc := c0_pos (q := q) (l := l)
  have hset : ∀ n : ℕ, tq hq j l + η ≤ n → settledFull q l n := fun n hn m hm => by
    have hmn : (n:ℝ) ≤ m := by exact_mod_cast hm
    exact h1 m (by linarith)
  have ht : 0 < tq hq j l + (-η - 1) := by
    by_contra h
    have : (tq hq j l + (-η - 1)) * c0 q l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hc.le
    linarith
  have hc1 := Nat.le_ceil (tq hq j l + η)
  have hmem : settledFull q l (nFull q l) := Nat.sInf_mem (s := {n | settledFull q l n}) ⟨_, hset _ hc1⟩
  refine ⟨⟨_, hset _ hc1⟩, ?_, ?_⟩
  · by_contra h
    push Not at h
    set m := ⌊tq hq j l - η⌋₊ with hm
    have m1 : (m:ℝ) ≤ tq hq j l - η := Nat.floor_le (by linarith)
    have m2 : tq hq j l - η < m + 1 := Nat.lt_floor_add_one _
    have m3 : nFull q l ≤ m := Nat.le_floor h
    have m4 : (tq hq j l + (-η - 1)) * c0 q l ≤ m * c0 q l := by gcongr; linarith
    have m5 : m * c0 q l ≤ (tq hq j l + -η) * c0 q l := by gcongr; linarith
    obtain ⟨w1, w2⟩ := wcov_spec (l := l) hq (by omega) (show q ≤ j + 2 by omega) (by omega)
    obtain ⟨v1, v2⟩ := wcov_spec (l := l) hq (by omega) (show q ≤ (j + 1) + 2 by omega) (by omega)
    have s1 := (hmem m m3 _ _).2 ⟨w2, Or.inl w1⟩
    rcases ((full_of ((h2 m (by linarith) (by linarith)).2 m1) v1 v2 _ _).1 s1).2 with h5 | h5
    · exact best_disjoint (show j < j + 1 by omega) (by omega) w1 h5
    · exact best_swap_false (by omega) (by omega) (by omega) w1 h5
  · have := Nat.sInf_le (s := {n | settledFull q l n}) (hset _ hc1)
    have h5 : (nFull q l : ℝ) ≤ ⌈tq hq j l + η⌉₊ := by exact_mod_cast this
    exact h5.trans_lt (Nat.ceil_lt_add_one (by linarith))

end LittExact
