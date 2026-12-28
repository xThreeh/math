import ZeilbergerUnfairBet.Exact.Types

/-!
# The second term for two pairs with close overlaps
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {A B A' B' : ℕ → Fin q}

theorem norm_mul_bd {a b : ℂ} {x y : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) : ‖a * b‖ ≤ x * y := by
  rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem norm_add_bd {a b : ℂ} {x y : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) : ‖a + b‖ ≤ x + y := (norm_add_le _ _).trans (add_le_add ha hb)

theorem norm_sub_bd {a b : ℂ} {x y : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) : ‖a - b‖ ≤ x + y := (norm_sub_le _ _).trans (add_le_add ha hb)

theorem norm_vv (hq : 2 ≤ q) (u v : ℕ → Fin q) : ‖(vv l u v : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (vv_nonneg l u v)]
  exact (vv_le l u v).trans (Gl_lt_one hq l).le

/-- `x / a ^ m ≤ 2 ^ (m - 2) x / a ^ 2` for the norm `a` of `1 / 2 + i τ`. -/
theorem inv_a (τ : ℝ) : ‖hp τ‖⁻¹ ≤ 2 := by
  have := half_le_norm_hp τ
  rw [show (2:ℝ) = (1 / 2)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) this

/-- The overlaps of two pairs are close, with bounds `w` for the values and `L w` for the derivatives. -/
structure Close (l : ℕ) (A B A' B' : ℕ → Fin q) (w L : ℝ) : Prop where
  w0 : 0 ≤ w
  L1 : 1 ≤ L
  U : ‖(vv l A A - vv l A' A' : ℂ)‖ ≤ w
  V : vv l B B = vv l B' B'
  P : ‖(vv l B A - vv l B' A' : ℂ)‖ ≤ w
  Q : ‖(vv l A B - vv l A' B' : ℂ)‖ ≤ w
  dU : ‖dd l A A - dd l A' A'‖ ≤ L * w
  dV : dd l B B = dd l B' B'
  dP : ‖dd l B A - dd l B' A'‖ ≤ L * w
  dQ : ‖dd l A B - dd l A' B'‖ ≤ L * w

variable {w L : ℝ}

theorem Close.H (hq : 2 ≤ q) (h : Close l A B A' B' w L) (τ : ℝ) : ‖Hv l A B τ - Hv l A' B' τ‖ ≤ 7 * ‖hp τ‖ * w := by
  have e : Hv l A B τ - Hv l A' B' τ = (vv l A A - vv l A' A') * (hp (-τ) + vv l B B) -
      ((vv l B A - vv l B' A') * vv l A B + vv l B' A' * (vv l A B - vv l A' B')) := by
    rw [Hv, Hv, h.V]; ring
  have h0 := half_le_norm_hp τ
  have hw := h.w0
  have h1 : ‖hp (-τ) + vv l B B‖ ≤ ‖hp τ‖ + 1 := norm_add_bd (norm_hp_neg τ).le (norm_vv hq _ _)
  rw [e]
  refine (norm_sub_bd (norm_mul_bd h.U h1) (norm_add_bd (norm_mul_bd h.P (norm_vv hq _ _)) (norm_mul_bd (norm_vv hq _ _) h.Q))).trans ?_
  nlinarith

theorem Close.E (h : Close l A B A' B' w L) : ‖(eW l A B - eW l A' B' : ℂ)‖ ≤ 3 * w := by
  have e : (eW l A B - eW l A' B' : ℂ) = (vv l A A - vv l A' A') - (vv l B A - vv l B' A') - (vv l A B - vv l A' B') := by
    rw [eW, eW, h.V]; push_cast; ring
  rw [e]
  exact (norm_sub_bd (norm_sub_bd h.U h.P) h.Q).trans (by linarith)

theorem Close.dE' (h : Close l A B A' B' w L) : ‖dE l A B - dE l A' B'‖ ≤ 3 * (L * w) := by
  have e : dE l A B - dE l A' B' = (dd l A A - dd l A' A') - (dd l B A - dd l B' A') - (dd l A B - dd l A' B') := by
    rw [dE, dE, h.dV]; ring
  rw [e]
  exact (norm_sub_bd (norm_sub_bd h.dU h.dP) h.dQ).trans (by linarith)

theorem norm_dE (hq : 2 ≤ q) : ‖dE l A B‖ ≤ 24 :=
  (norm_sub_bd (norm_sub_bd (norm_add_bd (ov_tl_bound hq A A) (ov_tl_bound hq B B)) (ov_tl_bound hq B A)) (ov_tl_bound hq A B)).trans (by norm_num)

theorem norm_eW (hq : 2 ≤ q) (he : 0 ≤ eW l A B) : ‖(eW l A B : ℂ)‖ ≤ 3 := by
  rw [Complex.norm_real, Real.norm_of_nonneg he, eW]
  have := vv_le l A A; have := vv_le l B B; have := vv_nonneg l B A; have := vv_nonneg l A B; have := Gl_lt_one hq l
  linarith

theorem norm_dH (hq : 2 ≤ q) (τ : ℝ) : ‖dH l A B τ‖ ≤ 60 * ‖hp τ‖ := by
  have h0 := half_le_norm_hp τ
  have h1 : ‖hp (-τ) + vv l B B‖ ≤ ‖hp τ‖ + 1 := norm_add_bd (norm_hp_neg τ).le (norm_vv hq _ _)
  have h2 : ‖hp τ + vv l A A‖ ≤ ‖hp τ‖ + 1 := norm_add_bd le_rfl (norm_vv hq _ _)
  refine (norm_sub_bd (norm_add_bd (norm_mul_bd (ov_tl_bound hq A A) h1) (norm_mul_bd h2 (ov_tl_bound hq B B)))
    (norm_add_bd (norm_mul_bd (ov_tl_bound hq B A) (norm_vv hq A B)) (norm_mul_bd (norm_vv hq B A) (ov_tl_bound hq A B)))).trans ?_
  linarith

theorem Close.dH' (hq : 2 ≤ q) (h : Close l A B A' B' w L) (τ : ℝ) : ‖dH l A B τ - dH l A' B' τ‖ ≤ 43 * ‖hp τ‖ * (L * w) := by
  have h0 := half_le_norm_hp τ
  have hw := h.w0
  have hL := h.L1
  have hLw : w ≤ L * w := le_mul_of_one_le_left hw hL
  have h1 : ‖hp (-τ) + vv l B B‖ ≤ ‖hp τ‖ + 1 := norm_add_bd (norm_hp_neg τ).le (norm_vv hq _ _)
  have e : dH l A B τ - dH l A' B' τ = (dd l A A - dd l A' A') * (hp (-τ) + vv l B B) + (vv l A A - vv l A' A') * dd l B B -
      (((dd l B A - dd l B' A') * vv l A B + dd l B' A' * (vv l A B - vv l A' B')) +
        ((vv l B A - vv l B' A') * dd l A B + vv l B' A' * (dd l A B - dd l A' B'))) := by
    rw [dH, dH, h.V, h.dV]; ring
  rw [e]
  refine (norm_sub_bd (norm_add_bd (norm_mul_bd h.dU h1) (norm_mul_bd h.U (ov_tl_bound hq B B)))
    (norm_add_bd (norm_add_bd (norm_mul_bd h.dP (norm_vv hq _ _)) (norm_mul_bd (ov_tl_bound hq _ _) h.Q))
      (norm_add_bd (norm_mul_bd h.P (ov_tl_bound hq _ _)) (norm_mul_bd (norm_vv hq _ _) h.dQ)))).trans ?_
  have : 0 ≤ (‖hp τ‖ - 1 / 2) * (L * w) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem norm_invH (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) (hE : 1 ≤ eW l A B) (τ : ℝ) :
    ‖(Hv l A B τ)⁻¹‖ ≤ 1274 / ‖hp τ‖ ^ 2 := by
  have h := (kk_ker hq hl hAB (by linarith)).dec.bd τ
  rw [kk, div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) hE).trans h

set_option maxHeartbeats 1000000 in
theorem Close.kk (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) (hAB' : ∃ i < l, A' i ≠ B' i) (hE : 1 ≤ eW l A B) (hE' : 1 ≤ eW l A' B')
    (h : Close l A B A' B' w L) : Dec (fun τ => kk l A B τ - kk l A' B' τ) (10 ^ 8 * w) := by
  refine ⟨(kk_cont hq hl hAB).sub (kk_cont hq hl hAB'), fun τ => ?_⟩
  have n1 := Hv_ne hq hl hAB τ
  have n2 := Hv_ne hq hl hAB' τ
  have b1 := norm_invH hq hl hAB hE τ
  have b2 := norm_invH hq hl hAB' hE' τ
  have hw := h.w0
  have ha := hp_pos τ
  have ha2 := inv_a τ
  have e : LittExact.kk l A B τ - LittExact.kk l A' B' τ = (eW l A B - eW l A' B') * (Hv l A B τ)⁻¹ -
      eW l A' B' * ((Hv l A B τ - Hv l A' B' τ) * ((Hv l A B τ)⁻¹ * (Hv l A' B' τ)⁻¹)) := by
    rw [LittExact.kk, LittExact.kk]; field_simp; ring
  rw [e]
  refine (norm_sub_bd (norm_mul_bd h.E b1) (norm_mul_bd (norm_eW hq (by linarith)) (norm_mul_bd (h.H hq τ) (norm_mul_bd b1 b2)))).trans ?_
  have e2 : 3 * w * (1274 / ‖hp τ‖ ^ 2) + 3 * (7 * ‖hp τ‖ * w * (1274 / ‖hp τ‖ ^ 2 * (1274 / ‖hp τ‖ ^ 2))) =
      w / ‖hp τ‖ ^ 2 * (3 * 1274 + 3 * 7 * 1274 * 1274 * ‖hp τ‖⁻¹) := by field_simp
  have e3 : 10 ^ 8 * w / ‖hp τ‖ ^ 2 = w / ‖hp τ‖ ^ 2 * 10 ^ 8 := by ring
  rw [e2, e3]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

set_option maxHeartbeats 1000000 in
theorem Close.rk (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) (hAB' : ∃ i < l, A' i ≠ B' i) (hE : 1 ≤ eW l A B) (hE' : 1 ≤ eW l A' B')
    (h : Close l A B A' B' w L) : Dec (fun τ => rk l A B τ - rk l A' B' τ) (10 ^ 14 * (l + 1) * (L * w)) := by
  refine ⟨(rk_dec hq hl hAB).cont.sub (rk_dec hq hl hAB').cont, fun τ => ?_⟩
  have n1 := Hv_ne hq hl hAB τ
  have n2 := Hv_ne hq hl hAB' τ
  have b1 := norm_invH hq hl hAB hE τ
  have b2 := norm_invH hq hl hAB' hE' τ
  have hw := h.w0
  have hL := h.L1
  have hLw : w ≤ L * w := le_mul_of_one_le_left hw hL
  have ha := hp_pos τ
  have ha2 := inv_a τ
  have hk := (h.kk hq hl hAB hAB' hE hE').bd τ
  have hD := h.H hq τ
  set u := (Hv l A B τ)⁻¹
  set u' := (Hv l A' B' τ)⁻¹
  set a := ‖hp τ‖
  have e : LittExact.rk l A B τ - LittExact.rk l A' B' τ = l * (LittExact.kk l A B τ - LittExact.kk l A' B' τ) +
      (((dE l A B - dE l A' B') * u - dE l A' B' * ((Hv l A B τ - Hv l A' B' τ) * (u * u'))) -
      (((eW l A B - eW l A' B') * (dH l A B τ * (u * u)) + eW l A' B' * ((dH l A B τ - dH l A' B' τ) * (u * u))) -
        eW l A' B' * (dH l A' B' τ * ((Hv l A B τ - Hv l A' B' τ) * (u * (u * u') + u * (u' * u')))))) := by
    simp only [LittExact.rk, u, u']; field_simp; ring
  have c0 : ‖(l:ℂ) * (LittExact.kk l A B τ - LittExact.kk l A' B' τ)‖ ≤ l * (10 ^ 8 * w / a ^ 2) := by
    rw [norm_mul]; simp only [Complex.norm_natCast]; gcongr
  have uu := norm_mul_bd b1 b1
  have uu' := norm_mul_bd b1 b2
  have u'u' := norm_mul_bd b2 b2
  have c1 := norm_mul_bd h.dE' b1
  have c2 := norm_mul_bd (norm_dE (A := A') (B := B') (l := l) hq) (norm_mul_bd hD uu')
  have c3 := norm_mul_bd h.E (norm_mul_bd (norm_dH (A := A) (B := B) (l := l) hq τ) uu)
  have c4 := norm_mul_bd (norm_eW hq (by linarith : 0 ≤ eW l A' B')) (norm_mul_bd (h.dH' hq τ) uu)
  have c5 := norm_mul_bd (norm_eW hq (by linarith : 0 ≤ eW l A' B')) (norm_mul_bd (norm_dH (A := A') (B := B') (l := l) hq τ)
    (norm_mul_bd hD (norm_add_bd (norm_mul_bd b1 uu') (norm_mul_bd b1 u'u'))))
  rw [e]
  refine (norm_add_bd c0 (norm_sub_bd (norm_sub_bd c1 c2) (norm_sub_bd (norm_add_bd c3 c4) c5))).trans ?_
  have ia : 0 < a⁻¹ := inv_pos.2 ha
  have hz : 0 ≤ L * w / a ^ 2 := by positivity
  have d0 : l * (10 ^ 8 * w / a ^ 2) ≤ l * 10 ^ 8 * (L * w / a ^ 2) := by
    rw [mul_div_assoc, ← mul_assoc]; gcongr
  have d1 : 3 * (L * w) * (1274 / a ^ 2) = 3 * 1274 * (L * w / a ^ 2) := by ring
  have hww : w / a ^ 2 ≤ L * w / a ^ 2 := by gcongr
  have hw2 : 0 ≤ w / a ^ 2 := by positivity
  have d2 : 24 * (7 * a * w * (1274 / a ^ 2 * (1274 / a ^ 2))) ≤ 24 * 7 * 1274 ^ 2 * 2 * (L * w / a ^ 2) := by
    calc _ = 24 * 7 * 1274 ^ 2 * (a⁻¹ * (w / a ^ 2)) := by field_simp
      _ ≤ 24 * 7 * 1274 ^ 2 * (2 * (L * w / a ^ 2)) := by gcongr
      _ = _ := by ring
  have d3 : 3 * w * (60 * a * (1274 / a ^ 2 * (1274 / a ^ 2))) ≤ 3 * 60 * 1274 ^ 2 * 2 * (L * w / a ^ 2) := by
    calc _ = 3 * 60 * 1274 ^ 2 * (a⁻¹ * (w / a ^ 2)) := by field_simp
      _ ≤ 3 * 60 * 1274 ^ 2 * (2 * (L * w / a ^ 2)) := by gcongr
      _ = _ := by ring
  have d4 : 3 * (43 * a * (L * w) * (1274 / a ^ 2 * (1274 / a ^ 2))) ≤ 3 * 43 * 1274 ^ 2 * 2 * (L * w / a ^ 2) := by
    calc _ = 3 * 43 * 1274 ^ 2 * (a⁻¹ * (L * w / a ^ 2)) := by field_simp
      _ ≤ 3 * 43 * 1274 ^ 2 * (2 * (L * w / a ^ 2)) := by gcongr
      _ = _ := by ring
  have d5 : 3 * (60 * a * (7 * a * w * (1274 / a ^ 2 * (1274 / a ^ 2 * (1274 / a ^ 2)) + 1274 / a ^ 2 * (1274 / a ^ 2 * (1274 / a ^ 2))))) ≤
      3 * 60 * 7 * 2 * 1274 ^ 3 * (2 * 2) * (L * w / a ^ 2) := by
    calc _ = 3 * 60 * 7 * 2 * 1274 ^ 3 * (a⁻¹ * a⁻¹ * (w / a ^ 2)) := by field_simp; ring
      _ ≤ 3 * 60 * 7 * 2 * 1274 ^ 3 * ((2 * 2) * (L * w / a ^ 2)) := by gcongr
      _ = _ := by ring
  have e3 : 10 ^ 14 * ((l:ℝ) + 1) * (L * w) / a ^ 2 = l * 10 ^ 14 * (L * w / a ^ 2) + 10 ^ 14 * (L * w / a ^ 2) := by ring
  rw [e3]
  have d6 : l * 10 ^ 8 * (L * w / a ^ 2) ≤ l * 10 ^ 14 * (L * w / a ^ 2) := by gcongr <;> norm_num
  linarith

end LittExact
