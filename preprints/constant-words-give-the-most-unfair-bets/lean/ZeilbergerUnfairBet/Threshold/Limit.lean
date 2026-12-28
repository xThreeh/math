import ZeilbergerUnfairBet.Threshold.Bounds

/-!
# The estimates for all the pairs of long words
-/

open Filter Topology

namespace LittThreshold

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem c0_mul_tendsto (hq : 2 ≤ q) : Tendsto (fun l : ℕ => c0 q l * (l + 4)) atTop (𝓝 0) := by
  obtain ⟨h0, h1⟩ := inv_bounds hq
  have h2 := tendsto_self_mul_const_pow_of_lt_one h0.le (by linarith : (q:ℝ)⁻¹ < 1)
  have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le (by linarith : (q:ℝ)⁻¹ < 1)).const_mul 4
  have h4 := h2.add h3
  rw [mul_zero, add_zero] at h4
  exact h4.congr fun l => by unfold c0; ring

theorem half_tendsto {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Tendsto (fun l : ℕ => r ^ (l / 6)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (Nat.tendsto_div_const_atTop (by norm_num))

omit [NeZero q] in
theorem large_ev (hq : 2 ≤ q) : ∀ᶠ l in atTop, Large q l := by
  have h1 := (half_tendsto (r := 3 / 4) (by norm_num) (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1 / 20384 by norm_num))
  have h2 := (c0_mul_tendsto hq).eventually (ge_mem_nhds (show (0:ℝ) < 1 / 10 ^ 13 by norm_num))
  filter_upwards [h1, h2] with l a b
  refine ⟨?_, ?_⟩
  · rw [pow_succ]
    have : (0:ℝ) ≤ (3 / 4) ^ (l / 6) := by positivity
    linarith
  · rw [le_div_iff₀ (by positivity)] at b; exact b

theorem Gl_tendsto (hq : 2 ≤ q) : Tendsto (Gl q) atTop (𝓝 (1 / ((q:ℝ) - 1))) := by
  obtain ⟨h0, h1⟩ := inv_bounds hq
  rw [← tendsto_add_atTop_iff_nat 1]
  have h3 := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le (by linarith : (q:ℝ)⁻¹ < 1)).const_sub 1).div_const ((q:ℝ) - 1)
  rw [sub_zero] at h3
  exact h3.congr fun k => (Gl_eq hq k).symm

/-- A conjectured pair. -/
def Conj (l : ℕ) (A B : ℕ → Fin q) : Prop := ∃ c, (∀ i < l, B i = c) ∧ (Shift l B A 1 ∨ Shift l A B 1)

theorem conj_bound (hq : 2 ≤ q) {l : ℕ} (hl : Large q l) (hl2 : 2 ≤ l) {A B : ℕ → Fin q} (hAB : ∃ i < l, A i ≠ B i)
    (h : Conj l A B) {N : ℕ} (hN : 0 < N) :
    ‖dlt l A B N - gap (Gl q l) (1 + Gl q l) (N * c0 q l)‖ ≤ 10 ^ 31 * (l + 4) / N := by
  obtain ⟨c, hB, h⟩ := h
  obtain ⟨h1, h2, h3⟩ := conj_values hl2 hB hAB h
  have h0 : 0 ≤ Gl q l := by rw [← vv_const hB]; exact vv_nonneg l B B
  have := delta_gap hq hl hAB (by rw [h3]; norm_num) (by rw [h1]; exact h0) hN
  rwa [h1, h2, h3, mul_one, Real.sqrt_sq (by linarith)] at this

theorem rival_bound (hq : 2 ≤ q) {x0 ε : ℝ} (hx0 : IsThr (1 / ((q:ℝ) - 1)) (1 + (q:ℝ)⁻¹) x0) (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ᶠ l in atTop, ∀ A B : ℕ → Fin q, (∃ i < l, A i ≠ B i) → 0 ≤ gW l A B → ¬ Conj l A B →
      ∀ N : ℕ, 0 < N → x0 + ε ≤ N * c0 q l →
        ‖dlt l A B N‖ + η / Real.sqrt (N * c0 q l) ≤ gap (Gl q l) (1 + Gl q l) (N * c0 q l) + 10 ^ 31 * (l + 4) / N := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨hy0, hy1⟩ := inv_bounds hq
  have hx2 : q = 2 → 6 / 5 ≤ x0 := by
    rintro rfl
    refine thr_two ?_
    norm_num at hx0
    exact hx0
  set G := 1 / ((q:ℝ) - 1) with hG
  have hG0 : 0 < G := div_pos one_pos (by linarith)
  have hG1 : G ≤ 1 := by rw [hG, div_le_one (by linarith)]; linarith
  have hx00 := hx0.1
  obtain ⟨η1, δ, hη1, hδ, hmar⟩ := margin hG0 hG1 (by linarith) hx0 hε
  obtain ⟨κ, hκ, hlow⟩ := gap_lower (show 0 < G / 2 by linarith) hx00
  refine ⟨min η1 (κ / 100), lt_min hη1 (by positivity), ?_⟩
  set η := min η1 (κ / 100)
  have n1 : η ≤ η1 := min_le_left _ _
  have n2 : η ≤ κ / 100 := min_le_right _ _
  set e := min (δ / 8) (G / 1000) with he
  have he0 : 0 < e := lt_min (by positivity) (by positivity)
  have e1 : e ≤ δ / 8 := min_le_left _ _
  have e2 : e ≤ G / 1000 := min_le_right _ _
  set t0 := min (δ / 16) (min (κ / 32) (G / 10000)) with ht0
  have ht00 : 0 < t0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have t1 : t0 ≤ δ / 16 := min_le_left _ _
  have t2 : t0 ≤ κ / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : t0 ≤ G / 10000 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [large_ev hq, eventually_ge_atTop 6, (Gl_tendsto hq).eventually (le_mem_nhds (show G - e < G by linarith)),
    (half_tendsto (r := 1 / 2) (by norm_num) (by norm_num)).eventually (ge_mem_nhds ht00)] with l hl hl6 hGl hht
  intro A B hAB hg hconj N hN hx
  have hhG : Gl q l < G := Gl_lt hq l
  have hh1 := Gl_lt_one hq l
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  set x := N * c0 q l with hxd
  have hx' : 0 < x := by linarith
  have hsx := Real.sqrt_pos.2 hx'
  have hErr : 0 ≤ (10:ℝ) ^ 31 * (l + 4) / N := by positivity
  have hl0 := hlow (Gl q l) (by linarith) hh1 x (by linarith)
  have hηκ : η / Real.sqrt x ≤ κ / 100 / Real.sqrt x := by gcongr
  have hκx : 0 < κ / Real.sqrt x := by positivity
  have hκ100 : κ / 100 / Real.sqrt x = κ / Real.sqrt x / 100 := by ring
  rcases hg.eq_or_lt with hg0 | hg0
  · rw [dlt_tie hq hl hAB hg0.symm, norm_zero]; linarith
  -- it is enough to bound the main term
  suffices H : 1 / 4 ≤ eW l A B ∧ gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) + η / Real.sqrt x ≤
      gap (Gl q l) (1 + Gl q l) x by
    have h1 := delta_gap hq hl hAB H.1 hg hN
    rw [← mul_assoc, ← hxd] at h1
    have h2 : 0 ≤ gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) := by
      have hEp : 0 < eW l A B := by linarith [H.1]
      obtain ⟨a1, -, -⟩ := tW_bounds hEp
      have hU := vv_nonneg l A A
      have hV := vv_nonneg l B B
      have hg1 : gW l A B < 1 := by
        have := vv_le l B B
        unfold gW; linarith
      have hT : 0 < tW l A B := lt_of_lt_of_le (by positivity) a1
      rw [gap_parts hg hg1 (Real.sqrt_pos.2 hT) (by positivity)]
      refine mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun v => dens_nonneg hg hg1 v)
    have h3 : ‖dlt l A B N‖ ≤ gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) + 10 ^ 31 * (l + 4) / N := by
      calc _ = ‖(gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) : ℂ) + (dlt l A B N - gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B))‖ := by
            congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real, Real.norm_of_nonneg h2]) h1)
    linarith [H.2]
  by_cases hB1 : Shift l B B 1
  · -- `B` is constant
    have hB : ∀ i < l, B i = B 0 := by
      intro i hi
      have := shift_mul hB1 i 0 (by omega)
      rwa [one_mul, zero_add] at this
    have h1 : ¬ Shift l B A 1 := fun h => hconj ⟨B 0, hB, Or.inl h⟩
    have h2 : ¬ Shift l A B 1 := fun h => hconj ⟨B 0, hB, Or.inr h⟩
    obtain ⟨hE, ρ, hρ, hgap⟩ := const_le (δ := δ) (e := e) (G := G) (m := l / 6) hq (by omega) (by omega) rfl hG hGl hhG
      (by linarith) hB h1 h2 hg0
    refine ⟨by linarith, ?_⟩
    have h3 := hmar (Gl q l) (by linarith) hhG x hx ρ hρ
    have h4 : η / Real.sqrt x ≤ η1 / Real.sqrt x := by gcongr
    linarith [hgap x hx'.le]
  · have hE := quarter hq (by omega) hB1 hg0
    refine ⟨hE, ?_⟩
    have hEp : 0 < eW l A B := by linarith
    obtain ⟨a1, -, -⟩ := tW_bounds hEp
    have hU := vv_nonneg l A A
    have hV := vv_nonneg l B B
    have hT : 0 < tW l A B := lt_of_lt_of_le (by positivity) a1
    have hg1 : gW l A B < 1 := by
      have := vv_le l B B
      unfold gW; linarith
    rcases nonconst_pair hq (m := l / 6) (by omega) (by omega) hB1 (A := A) with h1 | ⟨h1, h2⟩
    · have h3 := gap_le_small hg hg1 hT hEp hx'
      have h4 : 1 / 2 ≤ Real.sqrt (eW l A B) := Real.le_sqrt_of_sq_le (by linarith)
      have h5 : 8 * gW l A B / Real.sqrt (eW l A B * x) ≤ κ / 2 / Real.sqrt x := by
        rw [Real.sqrt_mul hEp.le, ← div_div]
        refine div_le_div_of_nonneg_right ?_ hsx.le
        rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h4)]
        calc _ ≤ κ / 2 * (1 / 2) := by linarith
          _ ≤ _ := by gcongr
      have h6 : κ / 2 / Real.sqrt x = κ / Real.sqrt x / 2 := by ring
      linarith
    · have h3 := nonconst_le hq (t := (1 / 2) ^ (l / 6)) (G := G) (x := x) (by positivity) hG (by linarith) (by linarith) h1 h2 hg0
        hx'.le (fun h => by linarith [hx2 h])
      linarith

end LittThreshold
