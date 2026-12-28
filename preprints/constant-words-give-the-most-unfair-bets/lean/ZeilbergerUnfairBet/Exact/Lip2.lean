import ZeilbergerUnfairBet.Exact.Lip

/-!
# The second term for two pairs with close overlaps: the integral
-/

open MeasureTheory Set Filter Topology PowerSeries

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {A B A' B' : ℕ → Fin q} {w L : ℝ}

open Classical in
/-- The derivatives of the overlap polynomials. -/
theorem dd_eq (l : ℕ) (u v : ℕ → Fin q) :
    dd l u v = ((∑ s ∈ Finset.range l, if 0 < s ∧ Shift l u v s then (s:ℝ) * ((q:ℝ)⁻¹) ^ s else 0 : ℝ) : ℂ) := by
  set f : ℕ → ℂ := fun n => coeff n (ov l u v : PowerSeries ℂ) with hf
  have hf0 : ∀ n, l ≤ n → f n = 0 := fun n hn => by
    simp only [hf, ov, coeff_mk]; rw [if_neg]; intro h; omega
  have h1 : ∀ i, coeff i (tl (ov l u v)) = ∑ n ∈ Finset.range l, if i < n then f n else 0 := by
    intro i
    rw [tl, coeff_mk, tsum_eq_sum (s := Finset.range (l - (i + 1))) fun j hj => hf0 _ (by rw [Finset.mem_range] at hj; omega)]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun j => j + (i + 1)) ?_ ?_ ?_ fun _ _ => rfl
    · intro j hj; simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢; omega
    · intro a _ b _ h; simpa using h
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_range, mem_setOf_eq] at hn
      exact ⟨n - (i + 1), by simp only [Finset.coe_range, mem_Iio]; omega, by simp only; omega⟩
  rw [dd, ev, tsum_eq_sum (s := Finset.range l) fun i hi => by
    rw [h1]; refine Finset.sum_eq_zero fun n hn => if_neg ?_
    rw [Finset.mem_range] at hi hn; omega]
  simp_rw [h1]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [← Finset.sum_filter, Finset.sum_const, show (Finset.range l).filter (fun i => i < n) = Finset.range n by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
  simp only [hf, ov, coeff_mk]
  by_cases h : 0 < n ∧ Shift l u v n
  · rw [if_pos ⟨⟨h.1, hn⟩, h.2⟩, if_pos h]; push_cast; simp
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1.1, h'.2⟩]; simp

theorem dd_le (l : ℕ) (u v : ℕ → Fin q) : ‖dd l u v‖ ≤ l * vv l u v := by
  classical
  have hy : (0:ℝ) ≤ (q:ℝ)⁻¹ := by positivity
  rw [dd_eq, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun s _ => by split_ifs <;> positivity), vv, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [Finset.mem_range] at hs
  split_ifs
  · gcongr
  · simp

theorem dd_congr {u v u' v' : ℕ → Fin q} (h : ∀ s, 0 < s → s < l → (Shift l u v s ↔ Shift l u' v' s)) : dd l u v = dd l u' v' := by
  classical
  rw [dd_eq, dd_eq]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  by_cases h0 : 0 < s
  · simp only [h0, true_and, h s h0 (Finset.mem_range.1 hs)]
  · simp [h0]

theorem rk_dec' (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) (τ : ℝ) : ‖rk l A B τ‖ ≤ 4 * (3822 * (l + 4)) :=
  (rk_dec hq hl hAB).le4 τ

set_option maxHeartbeats 1600000 in
/-- The second terms are close. -/
theorem Close.S2 (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) (hAB' : ∃ i < l, A' i ≠ B' i) (hE : 1 ≤ eW l A B) (hE' : 1 ≤ eW l A' B')
    (h : Close l A B A' B' w L) {x Y : ℝ} (hx : 0 ≤ x) (hY : 1 ≤ Y) (hxY : x ≤ Y) :
    ‖LittExact.S2 l A B x - LittExact.S2 l A' B' x‖ ≤ 10 ^ 21 * Y ^ 2 * (l + 4) * (L * w) := by
  have kA := kk_ker hq hl hAB (by linarith)
  have kA' := kk_ker hq hl hAB' (by linarith)
  have dk := h.kk hq hl hAB hAB' hE hE'
  have dr := h.rk hq hl hAB hAB' hE hE'
  obtain ⟨C1, t1⟩ := T1_dec hq hl hAB (by linarith) hx
  obtain ⟨C2, t2⟩ := T1_dec hq hl hAB' (by linarith) hx
  have hw := h.w0
  have hL := h.L1
  have hLw : w ≤ L * w := le_mul_of_one_le_left hw hL
  have hZ : 0 ≤ L * w := hw.trans hLw
  have e1 := kA.dec_exp t1 hx
  have e2 := kA'.dec_exp t2 hx
  rw [LittExact.S2, LittExact.S2, ← Lc_sub e1 e2]
  set Z := L * w
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have key : Dec (fun τ => T1 l A B x τ * Complex.exp (-(x * LittExact.kk l A B τ)) - T1 l A' B' x τ * Complex.exp (-(x * LittExact.kk l A' B' τ)))
      (2 * 10 ^ 20 * Y ^ 2 * (l + 4) * Z) := by
    refine ⟨e1.cont.sub e2.cont, fun τ => ?_⟩
    have ha := hp_pos τ
    set a := ‖hp τ‖ ^ 2
    have ha' : 0 < a := by positivity
    have k1 : ‖LittExact.kk l A B τ‖ ≤ 5096 := (kA.dec.le4 τ).trans (by norm_num)
    have k2 : ‖LittExact.kk l A' B' τ‖ ≤ 5096 := (kA'.dec.le4 τ).trans (by norm_num)
    have r2 := rk_dec' hq hl hAB' τ
    have dk1 : ‖LittExact.kk l A B τ - LittExact.kk l A' B' τ‖ ≤ 10 ^ 8 * Z / a := (dk.bd τ).trans (by gcongr)
    have dr1 := dr.bd τ
    have hxn : ‖(x:ℂ)‖ ≤ Y := by rw [Complex.norm_real, Real.norm_of_nonneg hx]; exact hxY
    have hxn2 : ‖(x / 2 : ℂ)‖ ≤ Y := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx]; simp; linarith
    have x1 := norm_exp_le (kA.re_mul hx τ)
    have dx : ‖Complex.exp (-(x * LittExact.kk l A B τ)) - Complex.exp (-(x * LittExact.kk l A' B' τ))‖ ≤ Y * (10 ^ 8 * Z / a) := by
      refine (exp_sub_exp (kA.re_mul hx τ) (kA'.re_mul hx τ)).trans ?_
      rw [← mul_sub]; exact norm_mul_bd hxn dk1
    have one : ‖(1:ℂ)‖ ≤ 1 := by simp
    have b1 := norm_mul_bd dr1 (norm_sub_bd one (norm_mul_bd hxn k1))
    have b2 := norm_mul_bd r2 (norm_mul_bd hxn dk1)
    have b3 := norm_mul_bd hxn2 (norm_mul_bd (norm_add_bd k1 k2) dk1)
    have dT := norm_add_bd (norm_sub_bd (norm_sub_bd b1 b2) dk1) b3
    have eT : (LittExact.rk l A B τ - LittExact.rk l A' B' τ) * (1 - x * LittExact.kk l A B τ) - LittExact.rk l A' B' τ * (x * (LittExact.kk l A B τ - LittExact.kk l A' B' τ)) -
        (LittExact.kk l A B τ - LittExact.kk l A' B' τ) + x / 2 * ((LittExact.kk l A B τ + LittExact.kk l A' B' τ) * (LittExact.kk l A B τ - LittExact.kk l A' B' τ)) =
        T1 l A B x τ - T1 l A' B' x τ := by rw [T1, T1]; ring
    rw [eT] at dT
    have nT : ‖T1 l A' B' x τ‖ ≤ 4 * (3822 * (l + 4)) * (1 + Y * 5096) + 5096 + Y * (5096 * 5096) :=
      norm_add_bd (norm_sub_bd (norm_mul_bd r2 (norm_sub_bd one (norm_mul_bd hxn k2))) k2) (norm_mul_bd hxn2 (norm_mul_bd k2 k2))
    have e : T1 l A B x τ * Complex.exp (-(x * LittExact.kk l A B τ)) - T1 l A' B' x τ * Complex.exp (-(x * LittExact.kk l A' B' τ)) =
        (T1 l A B x τ - T1 l A' B' x τ) * Complex.exp (-(x * LittExact.kk l A B τ)) +
          T1 l A' B' x τ * (Complex.exp (-(x * LittExact.kk l A B τ)) - Complex.exp (-(x * LittExact.kk l A' B' τ))) := by ring
    rw [e]
    refine (norm_add_bd (norm_mul_bd dT x1) (norm_mul_bd nT dx)).trans ?_
    set c : ℝ := (l:ℝ) + 4 with hc
    have hc4 : 4 ≤ c := by linarith
    have hc1 : (l:ℝ) + 1 ≤ c := by linarith
    have z0 : 0 ≤ Z / a := by positivity
    have m1 : (1:ℝ) + Y * 5096 ≤ 5097 * Y := by linarith
    have m2 : Y ≤ Y ^ 2 := by nlinarith
    have m3 : 1 ≤ Y * c := by nlinarith
    have m4 : Y ≤ Y ^ 2 * c := by nlinarith
    have m5 : Y ^ 2 ≤ Y ^ 2 * c := le_mul_of_one_le_right (by positivity) (by linarith)
    have m6 : Y * c ≤ Y ^ 2 * c := by gcongr
    have q1 : 10 ^ 14 * ((l:ℝ) + 1) * Z / a * (1 + Y * 5096) ≤ 10 ^ 14 * 5097 * (Y ^ 2 * c) * (Z / a) := by
      calc _ = 10 ^ 14 * (((l:ℝ) + 1) * (1 + Y * 5096)) * (Z / a) := by ring
        _ ≤ 10 ^ 14 * (c * (5097 * Y)) * (Z / a) := by gcongr
        _ = 10 ^ 14 * 5097 * (Y * c) * (Z / a) := by ring
        _ ≤ _ := by gcongr
    have q2 : 4 * (3822 * c) * (Y * (10 ^ 8 * Z / a)) ≤ 4 * 3822 * 10 ^ 8 * (Y ^ 2 * c) * (Z / a) := by
      calc _ = 4 * 3822 * 10 ^ 8 * (Y * c) * (Z / a) := by ring
        _ ≤ _ := by gcongr
    have q3 : 10 ^ 8 * Z / a ≤ 10 ^ 8 * (Y ^ 2 * c) * (Z / a) := by
      calc _ = 10 ^ 8 * 1 * (Z / a) := by ring
        _ ≤ _ := by gcongr; linarith
    have q4 : Y * ((5096 + 5096) * (10 ^ 8 * Z / a)) ≤ 10192 * 10 ^ 8 * (Y ^ 2 * c) * (Z / a) := by
      calc _ = 10192 * 10 ^ 8 * Y * (Z / a) := by ring
        _ ≤ _ := by gcongr
    have q5 : (4 * (3822 * c) * (1 + Y * 5096) + 5096 + Y * (5096 * 5096)) * (Y * (10 ^ 8 * Z / a)) ≤ 2 * 10 ^ 8 * 10 ^ 8 * (Y ^ 2 * c) * (Z / a) := by
      have : 4 * (3822 * c) * (1 + Y * 5096) + 5096 + Y * (5096 * 5096) ≤ 2 * 10 ^ 8 * (Y * c) := by
        have : 4 * (3822 * c) * (1 + Y * 5096) ≤ 4 * (3822 * c) * (5097 * Y) := by gcongr
        nlinarith
      calc _ = (4 * (3822 * c) * (1 + Y * 5096) + 5096 + Y * (5096 * 5096)) * (Y * 10 ^ 8) * (Z / a) := by ring
        _ ≤ 2 * 10 ^ 8 * (Y * c) * (Y * 10 ^ 8) * (Z / a) := by gcongr
        _ = _ := by ring
    have q6 : 2 * 10 ^ 20 * Y ^ 2 * c * Z / a = 2 * 10 ^ 20 * (Y ^ 2 * c) * (Z / a) := by ring
    rw [q6, mul_one]
    have : 0 ≤ Y ^ 2 * c * (Z / a) := by positivity
    linarith
  refine key.norm_Lc.trans ?_
  have : 0 ≤ Y ^ 2 * (l + 4) * Z := by positivity
  linarith

end LittExact
