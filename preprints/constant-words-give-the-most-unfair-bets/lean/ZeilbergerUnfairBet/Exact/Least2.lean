import ZeilbergerUnfairBet.Exact.Least

/-!
# The best bets before all the crossings
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {A B R : ℕ → Fin q} {c : Fin q} {α β : ℝ}

theorem L1_deriv (hq : 2 ≤ q) {y : ℝ} (hy : 0 < y) : (L1 (Gq q) y).re = -deriv (Jq q) y := by
  have h1 : ∀ y', 0 < y' → |Jq q y' - Jq q y - (y' - y) * -(L1 (Gq q) y).re| ≤ 16 * (y' - y) ^ 2 := by
    intro y' hy'
    have := L0_second (Gq_pos hq).le hy.le hy'.le
    rw [← Jq_L0 hq hy, ← Jq_L0 hq hy'] at this
    have h2 := (Complex.abs_re_le_norm _).trans this
    rw [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, ← Complex.ofReal_sub, Complex.re_ofReal_mul] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 1; ring
  have h2 := Jq_quad hq hy
  by_contra hne
  set d := |(L1 (Gq q) y).re + deriv (Jq q) y| with hd
  have hd0 : 0 < d := abs_pos.2 fun h => hne (by linarith)
  set t := d / 64 with ht
  have ht0 : 0 < t := by positivity
  have a1 := h1 (y + t) (by linarith)
  have a2 := h2 (y + t) (by linarith)
  rw [add_sub_cancel_left] at a1 a2
  have a3 : |t * ((L1 (Gq q) y).re + deriv (Jq q) y)| ≤ 32 * t ^ 2 := by
    have e : t * ((L1 (Gq q) y).re + deriv (Jq q) y) = (Jq q (y + t) - Jq q y - t * -(L1 (Gq q) y).re) - (Jq q (y + t) - Jq q y - t * deriv (Jq q) y) := by ring
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_of_pos ht0, ← hd, show d = 64 * t by rw [ht]; ring] at a3
  nlinarith

/-- The slope of the first term is negative before all the crossings. -/
theorem slope_top (hq : 2 ≤ q) (hα : 0 < α) (hβ : β < xtop hq) : ∃ m, 0 < m ∧ ∀ᶠ l in atTop, ∀ x ∈ Icc α β,
    (L1 (Gl q l) (x * (1 + Gl q l))).re ≤ -m := by
  have hG := Gq_pos hq
  have hG1 := Gq_le hq
  have bd := fun (h' x' : ℝ) (hh' : 0 ≤ h') (hx' : 0 ≤ x' ∧ x' ≤ max β 1) (h x : ℝ) (hh : 0 ≤ h) (hx : 0 ≤ x) (h1 : h' ≤ 1) =>
    (joint4 (h := h) (h' := h') hh hh' (y := x * (1 + h)) (y' := x' * (1 + h')) (M := 2 * max β 1) (by positivity) (mul_nonneg hx'.1 (by linarith))
      (by linarith [le_max_right β 1]) (by nlinarith [hx'.1, hx'.2])).1
  have hcont : ContinuousOn (fun x => -(L1 (Gq q) (x * (1 + Gq q))).re) (Icc α β) := by
    have hK : 0 ≤ 1000 * (2 * max β 1) * (1 + Gq q) := by have := le_max_right β 1; positivity
    refine LipschitzOnWith.continuousOn (K := ⟨_, hK⟩) (LipschitzOnWith.of_dist_le_mul fun x' hx' x hx => ?_)
    have h1 := bd (Gq q) x' hG.le ⟨hα.le.trans hx'.1, hx'.2.trans (le_max_left _ _)⟩ (Gq q) x hG.le (hα.le.trans hx.1) hG1
    rw [sub_self, abs_zero, zero_add, ← sub_mul, abs_mul, abs_of_pos (show 0 < 1 + Gq q by linarith)] at h1
    rw [Real.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (h1.trans (le_of_eq ?_))
    change _ = 1000 * (2 * max β 1) * (1 + Gq q) * _; ring
  obtain ⟨m, hm, hmin⟩ := pos_min hcont fun x hx => by
    have hx0 : 0 < x := hα.trans_le hx.1
    rw [L1_deriv hq (by positivity), neg_neg]
    refine (mode_spec hq).2.2.2.1 _ (by positivity) ?_
    have : x < mode hq / (1 + Gq q) := hx.2.trans_lt hβ
    rwa [lt_div_iff₀ (by linarith)] at this
  refine ⟨m / 2, by positivity, ?_⟩
  have hM := le_max_right β 1
  set M := max β 1
  filter_upwards [(Metric.tendsto_nhds.1 (Gl_tendsto' hq)) (m / 2 / (4000 * M ^ 2)) (by positivity)] with l h1 x hx
  rw [Real.dist_eq] at h1
  have hh0 : 0 ≤ Gl q l := by have := vv_nonneg l (fun _ => (0 : Fin q)) (fun _ => 0); rwa [vv_const (c := 0) (fun _ _ => rfl)] at this
  have hh1 := (Gl_lt_one hq l).le
  have hx0 : 0 ≤ x := hα.le.trans hx.1
  have hxM : x ≤ M := hx.2.trans (le_max_left _ _)
  have h2 := bd (Gl q l) x hh0 ⟨hx0, hxM⟩ (Gq q) x hG.le hx0 hh1
  rw [← mul_sub, abs_mul, abs_of_nonneg hx0, add_sub_add_left_eq_sub] at h2
  have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).2
  rw [Complex.sub_re] at h3
  have h4 := hmin x hx
  have h5 : 1000 * (2 * M) * (|Gl q l - Gq q| + x * |Gl q l - Gq q|) ≤ m / 2 := by
    rw [lt_div_iff₀ (by positivity)] at h1
    calc _ = 1000 * (2 * M) * ((1 + x) * |Gl q l - Gq q|) := by ring
      _ ≤ 1000 * (2 * M) * ((2 * M) * |Gl q l - Gq q|) := by gcongr; linarith
      _ = |Gl q l - Gq q| * (4000 * M ^ 2) := by ring
      _ ≤ _ := h1.le
  linarith

/-- The total overlap. -/
noncomputable def ww3 (l : ℕ) (A B : ℕ → Fin q) : ℝ := vv l A A + vv l B A + vv l A B

set_option maxHeartbeats 1600000 in
/-- Two pairs with few overlaps and the same constant word. -/
theorem least_cmp (hq : 2 ≤ q) (hα : 0 < α) (hβ : β < xtop hq) : ∃ m, 0 < m ∧ ∀ ε, 0 < ε → ∃ ω, 0 < ω ∧ ∀ᶠ l in atTop, ∀ A R B : ℕ → Fin q, ∀ c,
    (∀ i < l, B i = c) → (∃ i < l, A i ≠ B i) → (∃ i < l, R i ≠ B i) → ww3 l A B ≤ ω → ww3 l R B ≤ ww3 l A B → vv l R R = 0 → c0 q l ≤ ww3 l A B →
      ∀ N : ℕ, α ≤ N * c0 q l → N * c0 q l ≤ β →
        (dlt l A B N).re - (dlt l R B N).re ≤ -(m * (ww3 l A B - ww3 l R B + vv l A A)) + ε * ww3 l A B := by
  have hG := Gq_pos hq
  have hG1 := Gq_le hq
  have hY := le_max_right β 1
  set Y := max β 1 with hYd
  obtain ⟨D, hD, hmain⟩ := delta_second hq hY
  obtain ⟨m0, hm0, hsl⟩ := slope_top hq hα hβ
  set m := min (α * m0) (α * (Real.exp (-(2 * Y)) / 2200)) with hm
  have hm' : 0 < m := lt_min (by positivity) (by positivity)
  refine ⟨m, hm', fun ε hε => ?_⟩
  refine ⟨min (Gq q / 4) (ε / 4 / (2 * 10 ^ 10 * Y ^ 2)), lt_min (by positivity) (by positivity), ?_⟩
  filter_upwards [large2_ev hq, c0_small hq 1 (Y * 10 ^ 11) one_pos, hsl, c0_small hq 2 (2 * 10 ^ 21 * Y ^ 2) (show 0 < ε / 4 by positivity),
    c0_small hq 4 (2 * (D * (1 / α + 1))) (show 0 < ε / 4 by positivity), (Gl_tendsto' hq).eventually (lt_mem_nhds (show Gq q / 2 < Gq q by linarith)),
    eventually_ge_atTop 1]
    with l h1 h2 hsl s2 s3 hGl hl1 A R B c hB hAB hRB hw hwR hUR hwc N hN hNY
  have hε0 := c0_pos (q := q) (l := l)
  have hh1 := Gl_lt_one hq l
  have hNY' : N * c0 q l ≤ Y := hNY.trans (le_max_left _ _)
  have hx0 : 0 < N * c0 q l := hα.trans_le hN
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hx0
    · exact h
  have hNR : (0:ℝ) < N := by exact_mod_cast hN0
  have w1 : ww3 l A B ≤ Gq q / 4 := hw.trans (min_le_left _ _)
  have w2 : ww3 l A B * (2 * 10 ^ 10 * Y ^ 2) ≤ ε / 4 := by
    have := hw.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have uA := vv_nonneg l A A
  have pA := vv_nonneg l B A
  have qA := vv_nonneg l A B
  have uR := vv_nonneg l R R
  have pR := vv_nonneg l B R
  have qR := vv_nonneg l R B
  have eAA : ww3 l A B = vv l A A + vv l B A + vv l A B := rfl
  have eRR : ww3 l R B = vv l R R + vv l B R + vv l R B := rfl
  have hEA : 1 ≤ eW l A B := by rw [eW, vv_const hB]; linarith
  have hER : 1 ≤ eW l R B := by rw [eW, vv_const hB]; linarith
  have hgA : 0 ≤ gW l A B := by rw [gW, vv_const hB]; linarith
  have hgR : 0 ≤ gW l R B := by rw [gW, vv_const hB]; linarith
  rw [pow_one] at h2
  have m1 := hmain l h1 (by linarith) A B hAB (by linarith) hgA N hN0 hNY'
  have m2 := hmain l h1 (by linarith) R B hRB (by linarith) hgR N hN0 hNY'
  have t1 := main_top hq h1.1 hB hAB hgA hx0 hY hNY' (by linarith)
  have t2 := main_top hq h1.1 hB hRB hgR hx0 hY hNY' (by linarith)
  have hh0 : 0 ≤ Gl q l := by linarith
  have b2 := B2_lt hh0 hh1 (y := N * c0 q l * (1 + Gl q l)) (by positivity)
  have sl := hsl _ ⟨hN, hNY⟩
  have hl1' : (1:ℝ) ≤ l := by exact_mod_cast hl1
  have cl : Close l A B R B (2 * ww3 l A B) l := by
    have nn : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 2 * ww3 l A B → ‖(a - b : ℂ)‖ ≤ 2 * ww3 l A B := fun a b ha hb h => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have nd : ∀ u v u' v' : ℕ → Fin q, vv l u v + vv l u' v' ≤ 2 * ww3 l A B → ‖dd l u v - dd l u' v'‖ ≤ l * (2 * ww3 l A B) := fun u v u' v' h => by
      refine (norm_sub_bd (dd_le l u v) (dd_le l u' v')).trans ?_
      rw [← mul_add]; gcongr
    exact ⟨by linarith, hl1', nn _ _ uA uR (by linarith), rfl, nn _ _ pA pR (by linarith), nn _ _ qA qR (by linarith),
      nd _ _ _ _ (by linarith), rfl, nd _ _ _ _ (by linarith), nd _ _ _ _ (by linarith)⟩
  have m4 := cl.S2 hq h1.1 hAB hRB hEA hER hx0.le hY hNY'
  set x := N * c0 q l with hx
  set ε0 := c0 q l
  set w := ww3 l A B with hwd
  set w' := ww3 l R B with hwd'
  have hw0 : 0 < w := hε0.trans_le hwc
  set L : ℝ := (l:ℝ) + 4 with hL
  have hL1 : 1 ≤ L := by linarith
  change ‖_ - ((Ga l A B x : ℝ) : ℂ) - _‖ ≤ _ at m1
  change ‖_ - ((Ga l R B x : ℝ) : ℂ) - _‖ ≤ _ at m2
  have r1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans m1)).2
  have r2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans m2)).1
  have r3 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans m4)
  rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at r1 r2
  rw [Complex.sub_re] at r3
  have r4 := mul_le_mul_of_nonneg_left r3 hε0.le
  have t1' := (abs_le.1 t1).2
  have t2' := (abs_le.1 t2).1
  rw [← eAA] at t1'
  rw [← eRR, hUR] at t2'
  set a := (L1 (Gl q l) (x * (1 + Gl q l))).re
  set b := (B2 (Gl q l) (x * (1 + Gl q l))).re
  have z1 : ε0 * L ^ 3 / N ≤ 1 / α * (ε0 ^ 2 * L ^ 4) := by
    rw [div_le_iff₀ hNR]
    have : 1 ≤ 1 / α * x := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hα]; linarith
    calc ε0 * L ^ 3 = 1 * (ε0 * L ^ 3) := by ring
      _ ≤ (1 / α * x) * (ε0 * L ^ 4) := by
          refine mul_le_mul this ?_ (by positivity) (by positivity)
          gcongr <;> norm_num
      _ = _ := by rw [hx]; ring
  have q1 : 2 * (D * (ε0 * L ^ 3 / N + ε0 ^ 2 * L ^ 4)) ≤ ε / 4 * w := by
    calc _ ≤ 2 * (D * (1 / α * (ε0 ^ 2 * L ^ 4) + ε0 ^ 2 * L ^ 4)) := by gcongr
      _ = 2 * (D * (1 / α + 1)) * (ε0 * L ^ 4) * ε0 := by ring
      _ ≤ ε / 4 * w := by gcongr
  have q2 : ε0 * (10 ^ 21 * Y ^ 2 * L * (l * (2 * w))) ≤ ε / 4 * w := by
    calc _ ≤ ε0 * (10 ^ 21 * Y ^ 2 * L * (L * (2 * w))) := by gcongr; linarith
      _ = 2 * 10 ^ 21 * Y ^ 2 * (ε0 * L ^ 2) * w := by ring
      _ ≤ _ := by gcongr
  have hw'0 : 0 ≤ w' := by rw [eRR]; positivity
  have q3 : 10 ^ 10 * Y ^ 2 * w ^ 2 + 10 ^ 10 * Y ^ 2 * w' ^ 2 ≤ ε / 4 * w := by
    calc _ ≤ 10 ^ 10 * Y ^ 2 * w ^ 2 + 10 ^ 10 * Y ^ 2 * w ^ 2 := by gcongr
      _ = w * (2 * 10 ^ 10 * Y ^ 2) * w := by ring
      _ ≤ _ := by gcongr
  -- the sign of the main part
  have n1 : m ≤ α * m0 := min_le_left _ _
  have n2 : m ≤ α * (Real.exp (-(2 * Y)) / 2200) := min_le_right _ _
  have hexp : Real.exp (-(2 * Y)) ≤ Real.exp (-(x * (1 + Gl q l))) := Real.exp_le_exp.2 (by nlinarith)
  have p1 : x * (w - w') * a ≤ -(m * (w - w')) := by
    have h3 : x * a ≤ -m := by
      have : x * m0 ≥ α * m0 := by gcongr
      nlinarith
    calc _ = (w - w') * (x * a) := by ring
      _ ≤ (w - w') * -m := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = _ := by ring
  have p2 : x * vv l A A * (b - a) ≤ -(m * vv l A A) := by
    have h3 : x * (b - a) ≤ -m := by
      have e0 : 0 < Real.exp (-(2 * Y)) := Real.exp_pos _
      have h4 : b - a ≤ -(Real.exp (-(2 * Y)) / 2200) := by linarith
      have h5 : α * (Real.exp (-(2 * Y)) / 2200) ≤ x * (Real.exp (-(2 * Y)) / 2200) := by gcongr
      nlinarith
    calc _ = vv l A A * (x * (b - a)) := by ring
      _ ≤ vv l A A * -m := mul_le_mul_of_nonneg_left h3 uA
      _ = _ := by ring
  have e1 : x * ((vv l B A + vv l A B) * a + vv l A A * b) = x * w * a + x * vv l A A * (b - a) := by rw [eAA]; ring
  have e2 : x * ((vv l B R + vv l R B) * a + 0 * b) = x * w' * a := by rw [eRR, hUR]; ring
  rw [e1] at t1'
  rw [e2] at t2'
  have q4 : 0 < ε * w := by positivity
  linarith

end LittExact
