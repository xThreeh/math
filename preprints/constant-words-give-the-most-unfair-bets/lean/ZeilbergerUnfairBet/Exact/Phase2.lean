import ZeilbergerUnfairBet.Exact.Phase

/-!
# The most unfair bets between two crossings
-/

open Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {α β : ℝ}

/-- The main term is close to the difference of the probabilities. -/
theorem ga_close (hq : 2 ≤ q) (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ l in atTop, ∀ A B : ℕ → Fin q, 0 < gW l A B → ∀ n : ℕ, α ≤ n * c0 q l →
    ‖dlt l A B n - Ga l A B (n * c0 q l)‖ ≤ ε ∧ 0 ≤ Ga l A B (n * c0 q l) := by
  filter_upwards [large_ev hq, eventually_ge_atTop 3, c0_small hq 1 (10 ^ 31 / α) hε] with l hl hl3 h1 A B hg n hn
  have hc := c0_pos (q := q) (l := l)
  have hE := eW_ge hq hl3 hg
  have hx : 0 < n * c0 q l := hα.trans_le hn
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hx
    · exact h
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hAB : ∃ i < l, A i ≠ B i := by
    by_contra hc
    push Not at hc
    have : vv l A A = vv l B B := vv_congr fun s _ hs =>
      ⟨fun h i hi => by rw [← hc _ hi, ← hc _ (by omega)]; exact h i hi, fun h i hi => by rw [hc _ hi, hc _ (by omega)]; exact h i hi⟩
    have := bB_lt hg; linarith
  have h2 := delta_gap hq hl hAB hE hg.le hn0
  constructor
  · rw [Ga, mul_assoc]
    refine h2.trans (le_trans ?_ h1)
    rw [pow_one, div_mul_eq_mul_div, div_le_div_iff₀ hnR hα]
    have : 0 ≤ 10 ^ 31 * ((l:ℝ) + 4) := by positivity
    calc _ ≤ 10 ^ 31 * ((l:ℝ) + 4) * (n * c0 q l) := by gcongr
      _ = _ := by ring
  · have h3 := gap_kk hq hl hAB hE hg.le hx
    have hEp : 0 < eW l A B := by linarith
    obtain ⟨a1, -, -⟩ := tW_bounds hEp
    have hU := vv_nonneg l A A
    have hV := vv_nonneg l B B
    have hg1 : gW l A B < 1 := by
      have := vv_le l B B
      have := Gl_lt_one hq l
      unfold gW; linarith
    have hT : 0 < tW l A B := lt_of_lt_of_le (by positivity) a1
    rw [Ga, gap_parts hg.le hg1 (Real.sqrt_pos.2 hT) (by positivity)]
    exact mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun v => dens_nonneg hg.le hg1 v)

theorem re_bias (hl : 0 < l) (A B : Fin l → Fin q) (n : ℕ) : (dlt l (ext0 A) (ext0 B) n).re = bias n A B := by
  rw [dlt_bias hl, Complex.ofReal_re]

/-- The value of a best class. -/
theorem class_val (hq : 2 ≤ q) (hα : 0 < α) (β : ℝ) (i : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ l in atTop, ∀ A B : Fin l → Fin q, Best i A B →
    ∀ n : ℕ, α ≤ n * c0 q l → n * c0 q l ≤ β → |bias n A B - Jq q (En q i * (n * c0 q l))| ≤ ε := by
  have hE : 0 < En q i := lt_of_lt_of_le one_pos (En_one_le hq i)
  filter_upwards [ga_close hq hα (show 0 < ε / 2 by positivity), unif_J hq hE hα β (show 0 < ε / 2 by positivity), eventually_gt_atTop (2 * i), eventually_gt_atTop 1]
    with l h1 h2 h3 h4 A B hA n hn hnβ
  obtain ⟨A', c, hw, hB, e⟩ := hA.reduce n
  have hB' := const_ext hB
  obtain ⟨g, t, ee, -, -⟩ := hw.kk hq hB' h3
  have hh0 : 0 < Gl q l := by
    obtain ⟨hy0, -⟩ := inv_bounds hq
    refine lt_of_lt_of_le hy0 ?_
    have := Finset.single_le_sum (f := fun s => if 0 < s then ((q:ℝ)⁻¹) ^ s else 0) (fun s _ => by split_ifs <;> positivity)
      (Finset.mem_range.2 (show 1 < l by omega))
    simpa [Gl] using this
  have a1 := (h1 (ext0 A') (ext0 B) (by rw [g]; exact hh0) n hn).1
  have a2 := (h2 _ ⟨hn, hnβ⟩).le
  rw [Ga, g, t, ee, Real.sqrt_sq (by linarith), dlt_bias (by omega), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at a1
  rw [e]
  have := abs_sub_le (bias n A' B) (gap (Gl q l) (1 + Gl q l) (n * c0 q l * En q i)) (Jq q (En q i * (n * c0 q l)))
  linarith

set_option maxHeartbeats 1000000 in
/-- In a zone with a margin, every other pair is worse than some best class. -/
theorem zone_main (hq : 2 ≤ q) (hα : 0 < α) {M : ℝ → ℝ} (hM : Top q α β M) (I : Finset ℕ)
    (hI : ∀ i, i ∉ (I : Set ℕ) → ∃ η, 0 < η ∧ ∀ x ∈ Icc α β, Jq q (En q i * x) + η ≤ M x)
    (hT : ∃ η, 0 < η ∧ ∀ x ∈ Icc α β, Jq q ((1 + Gq q) * x) + η ≤ M x) (hMI : ∀ x ∈ Icc α β, ∃ i ∈ I, M x = Jq q (En q i * x)) :
    ∀ᶠ l in atTop, ∀ n : ℕ, α ≤ n * c0 q l → n * c0 q l ≤ β → (∀ i ∈ I, ∀ C D : Fin l → Fin q, Best i C D → 0 < bias n C D) ∧
      ∀ A B : Fin l → Fin q, A ≠ B → (∃ i ∈ I, Best i A B ∨ Best i B A) ∨ ∃ i ∈ I, ∀ C D : Fin l → Fin q, Best i C D → |bias n A B| < bias n C D := by
  obtain ⟨η, hη, f1⟩ := zone_gen hq hα hM I hI hT
  have hJ : ∀ i : ℕ, ∃ m, 0 < m ∧ ∀ x ∈ Icc α β, m ≤ Jq q (En q i * x) := fun i =>
    pos_min (Jq_cont hq hα (by linarith [En_one_le hq i])) fun x hx => (Jq_shape hq).2.1 _ (mul_pos (by linarith [En_one_le hq i]) (hα.trans_le hx.1))
  choose m hm hJm using hJ
  have hfin : ∃ m0, 0 < m0 ∧ ∀ i ∈ I, m0 ≤ m i := by
    rcases I.eq_empty_or_nonempty with rfl | h
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨i, hi, h1⟩ := I.exists_min_image m h
      exact ⟨m i, hm i, h1⟩
  obtain ⟨m0, hm0, hmI⟩ := hfin
  set ε := min η m0 / 4 with hε
  have hε0 : 0 < ε := by have := lt_min hη hm0; positivity
  have ε1 : 4 * ε ≤ η := by rw [hε]; linarith [min_le_left η m0]
  have ε2 : 4 * ε ≤ m0 := by rw [hε]; linarith [min_le_right η m0]
  have cv : ∀ᶠ l in atTop, ∀ i ∈ I, ∀ A B : Fin l → Fin q, Best i A B → ∀ n : ℕ, α ≤ n * c0 q l → n * c0 q l ≤ β →
      |bias n A B - Jq q (En q i * (n * c0 q l))| ≤ ε := (Finset.eventually_all I).2 fun i _ => class_val hq hα β i hε0
  have tl : ∀ᶠ l in atTop, ∀ i ∈ I, ∀ A B A' : ℕ → Fin q, ∀ c, (∀ i < l, B i = c) → Cls l i A c → A (l - 1) = c → 0 ≤ gW l A B → Wn l i A' c →
      ∀ N : ℕ, α ≤ N * c0 q l → N * c0 q l ≤ β → (dlt l A B N).re < (dlt l A' B N).re := (Finset.eventually_all I).2 fun i _ => by
    filter_upwards [tail_loses hq i hα (le_max_right β 1)] with l h A B A' c a b d e f N hN hN2
    exact h A B A' c a b d e f N hN (hN2.trans (le_max_left _ _))
  have big : ∀ᶠ l in atTop, ∀ i ∈ I, 2 * i < l := (Finset.eventually_all I).2 fun i _ => eventually_gt_atTop _
  filter_upwards [f1, cv, tl, ga_close hq hα hε0, large_ev hq, eventually_ge_atTop 3, big] with l f1 cv tl gc hl hl3 big n hn hnβ
  have hx : (n:ℝ) * c0 q l ∈ Icc α β := ⟨hn, hnβ⟩
  have hpos : ∀ i ∈ I, ∀ C D : Fin l → Fin q, Best i C D → 3 * ε ≤ bias n C D := fun i hi C D h => by
    have a1 := (abs_le.1 (cv i hi C D h n hn hnβ)).1
    have a2 := hJm i _ hx
    have a3 := hmI i hi
    linarith
  refine ⟨fun i hi C D h => by have := hpos i hi C D h; linarith, ?_⟩
  -- the class with the tail
  have hcls : ∀ A B : Fin l → Fin q, 0 < gW l (ext0 A) (ext0 B) → ∀ c, (∀ i, B i = c) → ∀ i ∈ I, Cls l i (ext0 A) c →
      Best i A B ∨ ∀ C D : Fin l → Fin q, Best i C D → |bias n A B| < bias n C D := by
    intro A B hg c hB i hi hA
    by_cases hc : ext0 A (l - 1) = c
    · right
      intro C D hCD
      obtain ⟨d, hd⟩ : ∃ d : Fin q, d ≠ c := ⟨_, hA.2.2⟩
      have hw := wj_spec (q := q) hA.1 hd
      have a1 := tl i hi _ (ext0 B) _ c (const_ext hB) hA hc hg.le hw n hn hnβ
      rw [re_bias (by omega), re_bias (by omega)] at a1
      have a2 : Best i (wj l i c d) B := ⟨c, hB, Or.inl hw⟩
      rw [a2.bias (big i hi) hCD] at a1
      obtain ⟨a3, a4⟩ := gc _ _ hg n hn
      rw [dlt_bias (by omega), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at a3
      have a5 := (abs_le.1 a3).1
      have a6 := hpos i hi C D hCD
      rw [abs_lt]; constructor <;> linarith
    · exact Or.inl ⟨c, hB, Or.inl ⟨hA, hc⟩⟩
  have key : ∀ A B : Fin l → Fin q, 0 < gW l (ext0 A) (ext0 B) → (∃ i ∈ I, Best i A B) ∨
      ∃ i ∈ I, ∀ C D : Fin l → Fin q, Best i C D → |bias n A B| < bias n C D := by
    intro A B hg
    rcases f1 _ _ hg with ⟨c, hB, i, hi, h⟩ | h
    · have hB' : ∀ i, B i = c := fun i => by have := hB i i.2; rwa [ext0_apply _ i.2] at this
      rcases h with h | h
      · rcases hcls A B hg c hB' i hi h with h | h
        · exact Or.inl ⟨i, hi, h⟩
        · exact Or.inr ⟨i, hi, h⟩
      · have h2 : Cls l i (ext0 (A ∘ Fin.rev)) c := h.congr fun k hk => (ext0_rev A hk).symm
        have eB : B ∘ Fin.rev = B := by funext k; simp [hB']
        have hg2 : 0 < gW l (ext0 (A ∘ Fin.rev)) (ext0 B) := by
          have e1 : vv l (ext0 (A ∘ Fin.rev)) (ext0 (A ∘ Fin.rev)) = vv l (ext0 A) (ext0 A) := by
            rw [← vv_rv (ext0 A) (ext0 A)]
            exact vv_congr fun s _ hs => ⟨fun h j hj => by rw [← ext0_rev A hj, ← ext0_rev A (by omega)]; exact h j hj,
              fun h j hj => by rw [ext0_rev A hj, ext0_rev A (by omega)]; exact h j hj⟩
          rw [gW, e1]; exact hg
        have eb : bias n (A ∘ Fin.rev) B = bias n A B := by rw [← bias_rev (by omega) n A B, eB]
        rcases hcls (A ∘ Fin.rev) B hg2 c hB' i hi h2 with h | h
        · refine Or.inl ⟨i, hi, ?_⟩
          obtain ⟨c', b1, b2⟩ := h
          refine ⟨c', b1, ?_⟩
          rcases b2 with b2 | b2
          · exact Or.inr b2
          · have : (A ∘ Fin.rev) ∘ Fin.rev = A := by funext k; simp
            rw [this] at b2; exact Or.inl b2
        · rw [eb] at h; exact Or.inr ⟨i, hi, h⟩
    · right
      obtain ⟨i, hi, e⟩ := hMI _ hx
      refine ⟨i, hi, fun C D hCD => ?_⟩
      have a1 := h _ hx
      have a2 := (abs_le.1 (cv i hi C D hCD n hn hnβ)).1
      obtain ⟨a3, a4⟩ := gc _ _ hg n hn
      rw [dlt_bias (by omega), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at a3
      obtain ⟨a5, a6⟩ := abs_le.1 a3
      have a7 := hpos i hi C D hCD
      rw [e] at a1
      rw [abs_lt]; constructor <;> linarith
  intro A B hAB
  rcases lt_trichotomy 0 (gW l (ext0 A) (ext0 B)) with h | h | h
  · rcases key A B h with ⟨i, hi, h⟩ | h
    · exact Or.inl ⟨i, hi, Or.inl h⟩
    · exact Or.inr h
  · right
    obtain ⟨i, hi, -⟩ := hMI _ hx
    refine ⟨i, hi, fun C D hCD => ?_⟩
    have h0 : |bias n A B| = 0 := by rw [abs_bias (by omega), dlt_tie hq hl (ne_iff.1 hAB) h.symm, norm_zero]
    rw [h0]; linarith [hpos i hi C D hCD]
  · rcases key B A (by unfold gW at *; linarith) with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
    · exact Or.inl ⟨i, hi, Or.inr h⟩
    · refine Or.inr ⟨i, hi, fun C D hCD => ?_⟩
      have := h C D hCD
      rwa [bias_swap, abs_neg] at this

/-- Around the crossing `j`, the most unfair bets are the ones of the class `j + 1` before it and the ones of the class `j` after it. -/
theorem around (hq : 2 ≤ q) (j : ℕ) {η : ℝ} (hη : 0 < η) (hα : xq hq (j + 1) < α) (hβ : j = 0 ∨ β < xq hq (j - 1)) :
    ∀ᶠ l in atTop, ∀ n : ℕ, α ≤ n * c0 q l → n * c0 q l ≤ β →
      (tq hq j l + η ≤ n → ∀ A B : Fin l → Fin q, MostUnfair n A B ↔ Best j A B ∨ Best j B A) ∧
      (n ≤ tq hq j l - η → ∀ A B : Fin l → Fin q, MostUnfair n A B ↔ Best (j + 1) A B ∨ Best (j + 1) B A) := by
  have hα0 : 0 < α := (xq_spec hq (j + 1)).1.trans hα
  obtain ⟨m1, m2, m3⟩ := Mj_facts (β := β) hq j hα hβ
  have z := zone_main hq hα0 m1 ({j, j + 1} : Finset ℕ) (by simpa using m2) m3 fun x hx => by
    rcases le_total (Jq q (En q j * x)) (Jq q (En q (j + 1) * x)) with h | h
    · exact ⟨j + 1, by simp, max_eq_right h⟩
    · exact ⟨j, by simp, max_eq_left h⟩
  filter_upwards [z, cross hq j hα0 (le_max_right β 1) hη, eventually_gt_atTop (2 * (j + 1))] with l z cr hl n hn hnβ
  obtain ⟨z1, z2⟩ := z n hn hnβ
  have cr2 : ∀ C D C' D' : Fin l → Fin q, Best j C D → Best (j + 1) C' D' →
      (tq hq j l + η ≤ n → bias n C' D' < bias n C D) ∧ (n ≤ tq hq j l - η → bias n C D < bias n C' D') := by
    intro C D C' D' h h'
    obtain ⟨A1, c1, w1, b1, e1⟩ := h.reduce n
    obtain ⟨A2, c2, w2, b2, e2⟩ := h'.reduce n
    have := cr _ _ _ _ c1 c2 (const_ext b1) w1 (const_ext b2) w2 n hn (hnβ.trans (le_max_left _ _))
    rwa [re_bias (by omega), re_bias (by omega), ← e1, ← e2] at this
  -- a class that beats the other one beats every pair
  have fin : ∀ a b : ℕ, a ∈ ({j, j + 1} : Finset ℕ) → (∀ i ∈ ({j, j + 1} : Finset ℕ), i = a ∨ i = b) → 2 * a < l → 2 * b < l →
      (∀ C D C' D' : Fin l → Fin q, Best a C D → Best b C' D' → bias n C' D' < bias n C D) → ∀ A B : Fin l → Fin q, MostUnfair n A B ↔ Best a A B ∨ Best a B A := by
    intro a b ha hab hal hbl hlt
    obtain ⟨C, D, hCD⟩ := best_exists hq (show a < l by omega)
    obtain ⟨C', D', hCD'⟩ := best_exists hq (show b < l by omega)
    have h0 := z1 a ha C D hCD
    have hb := hlt C D C' D' hCD hCD'
    have heq : ∀ A B : Fin l → Fin q, Best a A B ∨ Best a B A → |bias n A B| = bias n C D := by
      rintro A B (h | h)
      · rw [h.bias hal hCD, abs_of_pos h0]
      · rw [bias_swap, abs_neg, h.bias hal hCD, abs_of_pos h0]
    have hother : ∀ A B : Fin l → Fin q, A ≠ B → ¬ (Best a A B ∨ Best a B A) → |bias n A B| < bias n C D := by
      intro A B hne hn'
      rcases z2 A B hne with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
      · rcases hab i hi with rfl | rfl
        · exact absurd h hn'
        · have hbp := z1 i hi C' D' hCD'
          rcases h with h | h
          · rw [h.bias hbl hCD', abs_of_pos hbp]; exact hb
          · rw [bias_swap, abs_neg, h.bias hbl hCD', abs_of_pos hbp]; exact hb
      · rcases hab i hi with rfl | rfl
        · exact h C D hCD
        · exact (h C' D' hCD').trans hb
    intro A B
    constructor
    · rintro ⟨hne, h⟩
      by_contra h'
      have h1 := h C D hCD.ne
      rw [abs_of_pos h0] at h1
      exact absurd h1 (not_le.2 (hother A B hne h'))
    · intro h
      refine ⟨by rcases h with h | h; exacts [h.ne, h.ne.symm], fun A' B' hne => ?_⟩
      rw [heq A B h]
      by_cases h' : Best a A' B' ∨ Best a B' A'
      · exact (heq A' B' h').le
      · exact (hother A' B' hne h').le
  exact ⟨fun h => fin j (j + 1) (by simp) (by simp) (by omega) (by omega) fun C D C' D' a b => (cr2 C D C' D' a b).1 h,
    fun h => fin (j + 1) j (by simp) (by simp [or_comm]) (by omega) (by omega) fun C D C' D' a b => (cr2 C' D' C D b a).2 h⟩

end LittExact
