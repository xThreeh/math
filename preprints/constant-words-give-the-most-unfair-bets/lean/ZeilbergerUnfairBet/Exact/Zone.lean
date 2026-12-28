import ZeilbergerUnfairBet.Exact.Far

/-!
# The pairs that are not near the best classes lose by a fixed margin
-/

open Finset Filter Topology Set

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q} {c : Fin q} {α β : ℝ}

omit [NeZero q] in
/-- A finite number of margins. -/
theorem finite_margin {P : ℕ → ℝ → ℕ → Prop} (hP : ∀ i η η' l, η' ≤ η → P i η l → P i η' l) (K : ℕ)
    (h : ∀ i < K, ∃ η, 0 < η ∧ ∀ᶠ l in atTop, P i η l) : ∃ η, 0 < η ∧ ∀ᶠ l in atTop, ∀ i < K, P i η l := by
  induction K with
  | zero => exact ⟨1, one_pos, Eventually.of_forall fun l i hi => by omega⟩
  | succ K ih =>
    obtain ⟨η1, h1, e1⟩ := ih fun i hi => h i (by omega)
    obtain ⟨η2, h2, e2⟩ := h K (by omega)
    refine ⟨min η1 η2, lt_min h1 h2, ?_⟩
    filter_upwards [e1, e2] with l a b i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
    · exact hP _ _ _ _ (min_le_left _ _) (a i h3)
    · exact hP _ _ _ _ (min_le_right _ _) b

/-- The main term of the pair. -/
noncomputable def Ga (l : ℕ) (A B : ℕ → Fin q) (x : ℝ) : ℝ := gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B)

theorem Ga_rv (x : ℝ) : Ga l (rv l A) (rv l B) x = Ga l A B x := by
  obtain ⟨a, b, d⟩ := rv_values l A B
  rw [Ga, Ga, a, b, d]

theorem eW_ge (hq : 2 ≤ q) (hl : 3 ≤ l) (hg : 0 < gW l A B) : 1 / 4 ≤ eW l A B := by
  by_cases hB : Shift l B B 1
  · have hB : ∀ i < l, B i = B 0 := by
      intro i hi
      have := shift_mul hB i 0 (by omega)
      rwa [one_mul, zero_add] at this
    obtain ⟨-, c2⟩ := const_exact hq hB (A := A)
    rw [eW, vv_const hB]; linarith
  · exact quarter hq hl hB hg

theorem bB_lt (hg : 0 < gW l A B) : vv l A A < vv l B B := by unfold gW at hg; linarith

/-- The function `M` is above the functions of all the classes. -/
structure Top (q : ℕ) (α β : ℝ) (M : ℝ → ℝ) : Prop where
  m0 : ∃ m, 0 < m ∧ ∀ x ∈ Icc α β, m ≤ M x
  cls : ∀ i, ∀ x ∈ Icc α β, Jq q (En q i * x) ≤ M x
  top : ∀ x ∈ Icc α β, Jq q ((1 + Gq q) * x) ≤ M x

set_option maxHeartbeats 1600000 in
/-- The pairs without a constant word. -/
theorem far_nonconst (hq : 2 ≤ q) (hα : 0 < α) {M : ℝ → ℝ} (hM : Top q α β M) : ∃ η, 0 < η ∧ ∀ᶠ l in atTop, ∀ A B : ℕ → Fin q,
    0 < gW l A B → ¬ Shift l B B 1 → ∀ x ∈ Icc α β, Ga l A B x + η ≤ M x := by
  obtain ⟨m, hm, hm0⟩ := hM.m0
  obtain ⟨hy0, hy1⟩ := inv_bounds hq
  have hG := Gq_pos hq
  have hG1 := Gq_le hq
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  set η := m / 100 with hη
  have hη0 : 0 < η := by positivity
  refine ⟨η, hη0, ?_⟩
  set t0 := min (Gq q / 1000) (min (1 / 10000) (Real.sqrt α * m / 32)) with ht0
  have ht00 : 0 < t0 := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have k1 : t0 ≤ Gq q / 1000 := min_le_left _ _
  have k2 : t0 ≤ 1 / 10000 := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : t0 ≤ Real.sqrt α * m / 32 := (min_le_right _ _).trans (min_le_right _ _)
  have hE1 : 0 < En q 1 := lt_of_lt_of_le one_pos (En_one_le hq 1)
  filter_upwards [(half_tendsto (r := 1 / 2) (by norm_num) (by norm_num)).eventually (ge_mem_nhds ht00), eventually_ge_atTop 6,
    (Gl_tendsto' hq).eventually (le_mem_nhds (show Gq q * (999 / 1000) < Gq q by linarith)),
    unif_J hq one_pos hα β hη0, unif_J hq hE1 hα β hη0, unif_top hq hα β hη0,
    eventually_ge_atTop 6] with l h1 h2 h3 j1 j2 j3 _ A B hg hB x hx
  have hx0 : 0 < x := lt_of_lt_of_le hα hx.1
  have hE := eW_ge hq (by omega) hg
  have hh1 := Gl_lt_one hq l
  have hhG : Gl q l < Gq q := Gl_lt hq l
  have hU := vv_nonneg l A A
  have hV := vv_nonneg l B B
  have hP := vv_nonneg l B A
  have hQ := vv_nonneg l A B
  have hUV := bB_lt hg
  have hEp : 0 < eW l A B := by linarith
  obtain ⟨a1, a2, a3⟩ := tW_bounds hEp
  have hT : 0 < tW l A B := lt_of_lt_of_le (by positivity) a1
  have hT' : eW l A B * (2 * (1 + vv l A A + vv l B B) - eW l A B) ≤ tW l A B := by
    unfold eW tW; nlinarith [sq_nonneg (vv l B A - vv l A B)]
  have hgV : gW l A B ≤ vv l B B := by unfold gW; linarith
  have hgg : gW l A B < 1 := hgV.trans_lt ((vv_le l B B).trans_lt hh1)
  have hMx := hm0 x hx
  rw [Ga]
  rcases nonconst_pair hq (m := l / 6) (by omega) (by omega) hB (A := A) with n1 | ⟨n1, n2⟩
  · have b1 := gap_le_small hg.le hgg hT hEp hx0
    have b2 : Real.sqrt α / 2 ≤ Real.sqrt (eW l A B * x) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt hα.le]; nlinarith [hx.1]
    have b3 : 8 * gW l A B / Real.sqrt (eW l A B * x) ≤ m / 2 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) b2)]
      have : m / 2 * (Real.sqrt α / 2) ≤ m / 2 * Real.sqrt (eW l A B * x) := by gcongr
      linarith
    linarith
  set t := ((1:ℝ) / 2) ^ (l / 6)
  have hfin : ∀ E' : ℝ, |gap (Gl q l) (1 + Gl q l) (x * E') - Jq q (E' * x)| < η → Jq q (E' * x) ≤ M x →
      gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) ≤ 95 / 100 * gap (Gl q l) (1 + Gl q l) (x * E') →
      gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) + η ≤ M x := by
    intro E' c1 c2 c3
    have := (abs_lt.1 c1).2
    linarith
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  rcases Nat.lt_or_ge q 3 with hq3 | hq3
  · obtain rfl : q = 2 := by omega
    have hy : ((2:ℕ):ℝ)⁻¹ = 1 / 2 := by norm_num
    have hGv : Gq 2 = 1 := by rw [Gq]; norm_num
    rw [hy] at n1 n2
    rw [hGv] at h3 hhG j3
    have v1 : vv l B B ≤ 3336 / 10000 := by linarith
    obtain ⟨E', hE', key⟩ := gap_two (x := x) hg (by linarith) hh1 hgV v1 (S := 1 + vv l A A + vv l B B) (by linarith) (by linarith)
      (by linarith) (by linarith) a3 hT' a2 hx0
    have e1 : En 2 1 = 3 / 2 := by rw [En_succ, En_zero]; norm_num
    rcases hE' with rfl | rfl | rfl
    · refine hfin 1 (j1 x hx) ?_ key
      have := hM.cls 0 x hx; rwa [En_zero] at this
    · rw [e1] at j2
      refine hfin (3 / 2) (j2 x hx) ?_ key
      have := hM.cls 1 x hx; rwa [e1] at this
    · have c1 := (abs_lt.1 (j3 x hx)).2
      have c2 := hM.top x hx
      rw [hGv] at c2
      linarith
  · have hq3' : (3:ℝ) ≤ q := by exact_mod_cast hq3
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
    have key := gap_three (x := x) (S := 1 + vv l A A + vv l B B) (E' := 1) hg (by linarith) v3 (by linarith) (by linarith) v2 a3 hT' a2
      le_rfl (by linarith) hx0
    have h9 : 0 ≤ gap (Gl q l) (1 + Gl q l) (x * 1) := gap_nonneg (by linarith) hh1 (by linarith)
    have h8 := hM.cls 0 x hx
    rw [En_zero] at h8
    refine hfin 1 (j1 x hx) h8 (key.trans ?_)
    generalize gap (Gl q l) (1 + Gl q l) (x * 1) = z at h9
    linarith

set_option maxHeartbeats 1600000 in
/-- The classes that are not near the best ones, with a period or with a long common part with the constant word. -/
theorem far_const (hq : 2 ≤ q) (hα : 0 < α) {M : ℝ → ℝ} (hM : Top q α β M) (I : Set ℕ)
    (hI : ∀ i, i ∉ I → ∃ η, 0 < η ∧ ∀ x ∈ Icc α β, Jq q (En q i * x) + η ≤ M x) (K : ℕ) : ∃ η, 0 < η ∧ ∀ᶠ l in atTop,
    ∀ A B : ℕ → Fin q, 0 < gW l A B → ∀ c, (∀ i < l, B i = c) → (∃ i ∈ I, Cls l i A c ∨ Cls l i (rv l A) c) ∨
      (∀ s, 0 < s → s < l → s ≤ K → ¬ Shift l B A s ∧ ¬ Shift l A B s ∧ ¬ Shift l A A s) ∨ ∀ x ∈ Icc α β, Ga l A B x + η ≤ M x := by
  classical
  obtain ⟨m, hm, hm0⟩ := hM.m0
  -- the classes
  obtain ⟨η1, hη1, e1⟩ := finite_margin (P := fun i η l => i ∉ I → ∀ A B : ℕ → Fin q, ∀ c, (∀ i < l, B i = c) → Cls l i A c →
      ∀ x ∈ Icc α β, Ga l A B x + η ≤ M x) (fun i η η' l h1 h2 h3 A B c h4 h5 x hx => by have := h2 h3 A B c h4 h5 x hx; linarith) K
    fun i _ => by
      by_cases hi : i ∈ I
      · exact ⟨1, one_pos, Eventually.of_forall fun l h => absurd hi h⟩
      · obtain ⟨η, hη, h⟩ := hI i hi
        refine ⟨η / 2, by positivity, ?_⟩
        filter_upwards [far_cls hq hα β i (show 0 < η / 2 by positivity)] with l h1 _ A B c hB hc x hx
        have h2 := (abs_lt.1 (h1 A B c hB hc x hx)).2
        have h3 := h x hx
        rw [Ga]; linarith
  -- the periods
  obtain ⟨η2, hη2, e2⟩ := finite_margin (P := fun p η l => 2 ≤ p → ∀ A B : ℕ → Fin q, ∀ c, (∀ i < l, B i = c) → (∃ i < l, A i ≠ c) →
      MinPeriod l A p → ∀ x ∈ Icc α β, Ga l A B x + η ≤ M x)
    (fun i η η' l h1 h2 h3 A B c h4 h5 h6 x hx => by have := h2 h3 A B c h4 h5 h6 x hx; linarith) (K + 1)
    fun p _ => by
      by_cases hp : 2 ≤ p
      · obtain ⟨δ, hδ0, hδ1, h⟩ := far_period hq hp
        refine ⟨δ * m / 2, by positivity, ?_⟩
        filter_upwards [h, unif_J hq (lt_of_lt_of_le one_pos (En_one_le hq (p - 1))) hα β (show 0 < δ * m / 2 by positivity)] with l h1 h2 _ A B c hB hA hp' x hx
        have h3 := h1 A B c hB hA hp' x (lt_of_lt_of_le hα hx.1)
        have h4 := (abs_lt.1 (h2 x hx)).2
        have h5 := hM.cls (p - 1) x hx
        have h6 := hm0 x hx
        have h7 : gap (Gl q l) (1 + Gl q l) (x * En q (p - 1)) ≤ M x + δ * m / 2 := by linarith
        have h8 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ 1 - δ)
        have h9 := mul_le_mul_of_nonneg_left h6 hδ0.le
        have h10 : 0 ≤ δ * (δ * m / 2) := by positivity
        rw [Ga]
        linarith
      · exact ⟨1, one_pos, Eventually.of_forall fun l h => absurd h hp⟩
  refine ⟨min η1 η2, lt_min hη1 hη2, ?_⟩
  filter_upwards [e1, e2, eventually_ge_atTop 2] with l a1 a2 hl2 A B hg c hB
  have hA : ∃ i < l, A i ≠ c := by
    by_contra hc
    push Not at hc
    have : vv l A A = vv l B B := by rw [vv_const hc, vv_const hB]
    have := bB_lt hg; linarith
  by_cases h0 : ∃ i ∈ I, Cls l i A c ∨ Cls l i (rv l A) c
  · exact Or.inl h0
  push Not at h0
  refine Or.inr ?_
  by_cases hs : ∀ s, 0 < s → s < l → s ≤ K → ¬ Shift l B A s ∧ ¬ Shift l A B s ∧ ¬ Shift l A A s
  · exact Or.inl hs
  refine Or.inr fun x hx => ?_
  by_cases h1 : ∃ s, 0 < s ∧ s < l ∧ s ≤ K ∧ Shift l B A s
  · obtain ⟨s, s0, s1, s2, s3⟩ := h1
    obtain ⟨i, hi, hc⟩ := Cls.exists s1 hA ((shift_BA hB s).1 s3)
    have := a1 i (by omega) (fun h => (h0 i h).1 hc) A B c hB hc x hx
    linarith [min_le_left η1 η2]
  by_cases h2 : ∃ s, 0 < s ∧ s < l ∧ s ≤ K ∧ Shift l A B s
  · obtain ⟨s, s0, s1, s2, s3⟩ := h2
    have hB' : ∀ i < l, rv l B i = c := fun i hi => hB _ (by omega)
    have hA' : ∃ i < l, rv l A i ≠ c := by
      obtain ⟨i, hi, h⟩ := hA
      exact ⟨l - 1 - i, by omega, by rw [rv, show l - 1 - (l - 1 - i) = i by omega]; exact h⟩
    obtain ⟨i, hi, hc⟩ := Cls.exists s1 hA' ((shift_BA hB' s).1 ((shift_rv B A s).2 s3))
    have := a1 i (by omega) (fun h => (h0 i h).2 hc) (rv l A) (rv l B) c hB' hc x hx
    rw [Ga_rv] at this
    linarith [min_le_left η1 η2]
  · push Not at hs h1 h2
    obtain ⟨s, s0, s1, s2, s3⟩ := hs
    have s4 := s3 (h1 s s0 s1 s2) (h2 s s0 s1 s2)
    obtain ⟨p, hp, hp'⟩ := exists_minPeriod s0 s4
    have hp2 : 2 ≤ p := by
      by_contra hc
      have hp1 : p = 1 := by have := hp'.1; omega
      rw [hp1] at hp'
      have h3 : ∀ i < l, A i = A 0 := fun i hi => by
        have := shift_mul hp'.2.1 i 0 (by omega)
        rwa [one_mul, zero_add] at this
      have : vv l A A = vv l B B := by rw [vv_const h3, vv_const hB]
      have := bB_lt hg; linarith
    have := a2 p (by omega) hp2 A B c hB hA hp' x hx
    linarith [min_le_right η1 η2]

end LittExact
