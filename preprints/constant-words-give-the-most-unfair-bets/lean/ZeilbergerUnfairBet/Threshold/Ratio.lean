import ZeilbergerUnfairBet.Threshold.Rival

/-!
# The bets without a constant word are far below
-/

open MeasureTheory Set

namespace LittThreshold

theorem inv_exp_le {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 / (1 + t + t ^ 2 / 2) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (Real.quadratic_le_exp_of_nonneg ht)

/-- `exp (-u) u ^ 2` has its maximum at `2`. -/
theorem sq_exp_le {u : ℝ} (hu : 0 < u) : u ^ 2 * Real.exp (-u) ≤ 4 * Real.exp (-2) := by
  have h : u / 2 ≤ Real.exp (u / 2 - 1) := by have := Real.add_one_le_exp (u / 2 - 1); linarith
  have h2 : (u / 2) ^ 2 ≤ Real.exp (u / 2 - 1) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  rw [← Real.exp_nat_mul] at h2
  have e : Real.exp (-2) = Real.exp ((2:ℕ) * (u / 2 - 1)) * Real.exp (-u) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [e]
  have := Real.exp_pos (-u)
  nlinarith

/-- Decreasing part. -/
theorem sq_exp_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 2) : u ^ 2 * Real.exp (-u) ≤ v ^ 2 * Real.exp (-v) := by
  have hv0 : 0 < v := by linarith
  have h : Real.exp ((v - u) / 2) ≤ v / u := by
    have h1 := Real.add_one_le_exp (-((v - u) / 2))
    have h2 : Real.exp ((v - u) / 2) = (Real.exp (-((v - u) / 2)))⁻¹ := by rw [← Real.exp_neg, neg_neg]
    have h3 : u / v ≤ Real.exp (-((v - u) / 2)) := by
      refine le_trans ?_ h1
      rw [div_le_iff₀ hv0]; nlinarith
    rw [h2, ← inv_div u v]
    exact inv_anti₀ (by positivity) h3
  have h2 : Real.exp ((v - u) / 2) ^ 2 ≤ (v / u) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h 2
  rw [← Real.exp_nat_mul] at h2
  have e : Real.exp (-u) = Real.exp ((2:ℕ) * ((v - u) / 2)) * Real.exp (-v) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [e]
  have := Real.exp_pos (-v)
  calc _ ≤ u ^ 2 * ((v / u) ^ 2 * Real.exp (-v)) := by gcongr
    _ = _ := by field_simp

theorem sqrt_le_half {E : ℝ} (hE : 0 ≤ E) : Real.sqrt E ≤ (1 + E) / 2 := by
  have := Real.sq_sqrt hE
  nlinarith [sq_nonneg (Real.sqrt E - 1)]

theorem poly_1 {E z : ℝ} (hE0 : 49 / 100 ≤ E) (hE1 : E ≤ 17 / 10) (h0 : 0 ≤ z) (h1 : z ≤ 29 / 20) :
    (1 + E) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (4 + z) ^ 4 ≤
      97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + E * z) * (144 / 25 * (5 * (4 + z) ^ 2 - 72 / 5 * (4 + z) + 288 / 25)) := by
  have hz : 0 ≤ 29 / 20 - z := by linarith
  have a : 0 ≤ 97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + (49 / 100) * z) * (144 / 25 * (5 * (4 + z) ^ 2 - 72 / 5 * (4 + z) + 288 / 25)) -
      (1 + (49 / 100)) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (4 + z) ^ 4 := by
    have e : 97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + (49 / 100) * z) * (144 / 25 * (5 * (4 + z) ^ 2 - 72 / 5 * (4 + z) + 288 / 25)) -
      (1 + (49 / 100)) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (4 + z) ^ 4 =
        (4570410374472704/360547541015625) * z ^ 0 * (29 / 20 - z) ^ 5 + (3158868303056896/40060837890625) * z ^ 1 * (29 / 20 - z) ^ 4 + (67778566235453956/360547541015625) * z ^ 2 * (29 / 20 - z) ^ 3 + (75758162116324024/360547541015625) * z ^ 3 * (29 / 20 - z) ^ 2 + (25314063731823319/240365027343750) * z ^ 4 * (29 / 20 - z) ^ 1 + (193344709609724491/11537521312500000) * z ^ 5 * (29 / 20 - z) ^ 0 := by ring
    rw [e]; positivity
  have b : 0 ≤ 97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + (17 / 10) * z) * (144 / 25 * (5 * (4 + z) ^ 2 - 72 / 5 * (4 + z) + 288 / 25)) -
      (1 + (17 / 10)) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (4 + z) ^ 4 := by
    have e : 97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + (17 / 10) * z) * (144 / 25 * (5 * (4 + z) ^ 2 - 72 / 5 * (4 + z) + 288 / 25)) -
      (1 + (17 / 10)) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (4 + z) ^ 4 =
        (75019819385856/40060837890625) * z ^ 0 * (29 / 20 - z) ^ 5 + (1954011077968896/40060837890625) * z ^ 1 * (29 / 20 - z) ^ 4 + (8267336673574884/40060837890625) * z ^ 2 * (29 / 20 - z) ^ 3 + (13711903163044836/40060837890625) * z ^ 3 * (29 / 20 - z) ^ 2 + (9845948842545699/40060837890625) * z ^ 4 * (29 / 20 - z) ^ 1 + (40068088850873937/640973406250000) * z ^ 5 * (29 / 20 - z) ^ 0 := by ring
    rw [e]; positivity
  have h2 := mul_nonneg a (show 0 ≤ 17 / 10 - E by linarith)
  have h3 := mul_nonneg b (show 0 ≤ E - 49 / 100 by linarith)
  nlinarith [h2, h3]

theorem poly_2 {E z : ℝ} (hE0 : 49 / 100 ≤ E) (hE1 : E ≤ 17 / 10) (h1 : 29 / 20 ≤ z) :
    (1 + E) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (4 + z) ^ 4 ≤
      97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + E * z) * ((4 + z) ^ 2 * (1 + z) ^ 2 + 72 / 5 * ((4 + z) * (1 + z)) + (72 / 5) ^ 2 / 2) := by
  have hz : 0 ≤ z - 29 / 20 := by linarith
  have a : 0 ≤ 97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + (49 / 100) * z) * ((4 + z) ^ 2 * (1 + z) ^ 2 + 72 / 5 * ((4 + z) * (1 + z)) + (72 / 5) ^ 2 / 2) -
      (1 + (49 / 100)) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (4 + z) ^ 4 := by
    have e : 97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + (49 / 100) * z) * ((4 + z) ^ 2 * (1 + z) ^ 2 + 72 / 5 * ((4 + z) * (1 + z)) + (72 / 5) ^ 2 / 2) -
      (1 + (49 / 100)) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (4 + z) ^ 4 =
        (205782931579056859/1800000000000000) * (z - 29 / 20) ^ 0 + (9151186710354653/180000000000000) * (z - 29 / 20) ^ 1 + (4869561981581/187500000000) * (z - 29 / 20) ^ 2 + (2986825723159/225000000000) * (z - 29 / 20) ^ 3 + (31812313849/11250000000) * (z - 29 / 20) ^ 4 + (662171/3000000) * (z - 29 / 20) ^ 5 := by ring
    rw [e]; positivity
  have b : 0 ≤ 97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + (17 / 10) * z) * ((4 + z) ^ 2 * (1 + z) ^ 2 + 72 / 5 * ((4 + z) * (1 + z)) + (72 / 5) ^ 2 / 2) -
      (1 + (17 / 10)) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (4 + z) ^ 4 := by
    have e : 97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + (17 / 10) * z) * ((4 + z) ^ 2 * (1 + z) ^ 2 + 72 / 5 * ((4 + z) * (1 + z)) + (72 / 5) ^ 2 / 2) -
      (1 + (17 / 10)) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (4 + z) ^ 4 =
        (166071053096968927/400000000000000) * (z - 29 / 20) ^ 0 + (6043948652463071/10000000000000) * (z - 29 / 20) ^ 1 + (172851339892341/500000000000) * (z - 29 / 20) ^ 2 + (349095025747/3125000000) * (z - 29 / 20) ^ 3 + (44710595647/2500000000) * (z - 29 / 20) ^ 4 + (117981/100000) * (z - 29 / 20) ^ 5 := by ring
    rw [e]; positivity
  have h2 := mul_nonneg a (show 0 ≤ 17 / 10 - E by linarith)
  have h3 := mul_nonneg b (show 0 ≤ E - 49 / 100 by linarith)
  nlinarith [h2, h3]

theorem inv_sq_exp {b k : ℝ} (hb : 0 < b) (hk : 0 < k) : Real.exp (-(k / b)) / b ^ 2 = (k / b) ^ 2 * Real.exp (-(k / b)) / k ^ 2 := by
  field_simp

theorem core_two {E B z : ℝ} (hE0 : 49 / 100 ≤ E) (hE1 : E ≤ 17 / 10) (h0 : 0 ≤ z) (hB : 1 + z ≤ B) :
    (1 + E) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (Real.exp (-(24 / 5 / B)) / B ^ 2) ≤
      97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + E * z) * (Real.exp (-(24 / 5 / (4 + z))) / (4 + z) ^ 2) := by
  have hB0 : 0 < B := by linarith
  have hA : 0 < 4 + z := by linarith
  have hL : 0 ≤ (1 + E) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) := by positivity
  have hEz : 0 ≤ E * z := by positivity
  have hM : 0 ≤ 97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + E * z) := by nlinarith
  have hexp := Real.exp_pos (-(24 / 5 / (4 + z)))
  rcases le_total z (29 / 20) with hc | hc
  · have hp := poly_1 hE0 hE1 h0 hc
    set Q := 144 / 25 * (5 * (4 + z) ^ 2 - 72 / 5 * (4 + z) + 288 / 25) with hQ
    have hQ0 : 0 < Q := by rw [hQ]; nlinarith
    have e1 : Real.exp (-(24 / 5 / B)) / B ^ 2 ≤ Real.exp (-(24 / 5 / (4 + z))) * ((4 + z) ^ 2 / Q) := by
      rw [inv_sq_exp hB0 (by norm_num)]
      have h1 := sq_exp_le (show 0 < 24 / 5 / B by positivity)
      have ht : 0 ≤ 2 - 24 / 5 / (4 + z) := by
        have : 24 / 5 / (4 + z) ≤ 2 := by rw [div_le_iff₀ hA]; linarith
        linarith
      have h2 := inv_exp_le ht
      have h3 : Real.exp (-2) = Real.exp (-(24 / 5 / (4 + z))) * Real.exp (-(2 - 24 / 5 / (4 + z))) := by rw [← Real.exp_add]; congr 1; ring
      have h4 : 1 / (1 + (2 - 24 / 5 / (4 + z)) + (2 - 24 / 5 / (4 + z)) ^ 2 / 2) * (4 / (24 / 5) ^ 2) = (4 + z) ^ 2 / Q := by
        rw [hQ, one_div, ← div_eq_inv_mul, div_div, div_eq_div_iff (by positivity) hQ0.ne']
        field_simp; ring
      rw [← h4]
      calc _ ≤ 4 * Real.exp (-2) / (24 / 5) ^ 2 := by gcongr
        _ = Real.exp (-(24 / 5 / (4 + z))) * (Real.exp (-(2 - 24 / 5 / (4 + z))) * (4 / (24 / 5) ^ 2)) := by rw [h3]; ring
        _ ≤ _ := by gcongr
    refine (mul_le_mul_of_nonneg_left e1 hL).trans ?_
    have h5 := div_le_div_of_nonneg_right hp (show 0 ≤ Q * (4 + z) ^ 2 by positivity)
    calc _ = Real.exp (-(24 / 5 / (4 + z))) * ((1 + E) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (4 + z) ^ 4 / (Q * (4 + z) ^ 2)) := by field_simp
      _ ≤ Real.exp (-(24 / 5 / (4 + z))) * (97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + E * z) * Q / (Q * (4 + z) ^ 2)) := by gcongr
      _ = _ := by field_simp
  · have hp := poly_2 hE0 hE1 hc
    have hB1 : 0 < 1 + z := by linarith
    set Q := (4 + z) ^ 2 * (1 + z) ^ 2 + 72 / 5 * ((4 + z) * (1 + z)) + (72 / 5) ^ 2 / 2 with hQ
    have hQ0 : 0 < Q := by positivity
    have e1 : Real.exp (-(24 / 5 / B)) / B ^ 2 ≤ Real.exp (-(24 / 5 / (4 + z))) * ((4 + z) ^ 2 / Q) := by
      have h1 : Real.exp (-(24 / 5 / B)) / B ^ 2 ≤ Real.exp (-(24 / 5 / (1 + z))) / (1 + z) ^ 2 := by
        rw [inv_sq_exp hB0 (by norm_num), inv_sq_exp hB1 (by norm_num)]
        refine div_le_div_of_nonneg_right (sq_exp_anti (by positivity) (by gcongr) ?_) (by positivity)
        rw [div_le_iff₀ hB1]; linarith
      refine h1.trans ?_
      have ht : 24 / 5 / (1 + z) - 24 / 5 / (4 + z) = 72 / 5 / ((4 + z) * (1 + z)) := by field_simp; ring
      have h2 := inv_exp_le (show 0 ≤ 72 / 5 / ((4 + z) * (1 + z)) by positivity)
      have h3 : Real.exp (-(24 / 5 / (1 + z))) = Real.exp (-(24 / 5 / (4 + z))) * Real.exp (-(72 / 5 / ((4 + z) * (1 + z)))) := by
        rw [← Real.exp_add, ← ht]; congr 1; ring
      have h4 : 1 / (1 + 72 / 5 / ((4 + z) * (1 + z)) + (72 / 5 / ((4 + z) * (1 + z))) ^ 2 / 2) / (1 + z) ^ 2 = (4 + z) ^ 2 / Q := by
        rw [hQ, div_div, div_eq_div_iff (by positivity) (by positivity)]
        field_simp
      rw [h3, ← h4, mul_div_assoc]
      gcongr
    refine (mul_le_mul_of_nonneg_left e1 hL).trans ?_
    have h5 := div_le_div_of_nonneg_right hp (show 0 ≤ Q * (4 + z) ^ 2 by positivity)
    calc _ = Real.exp (-(24 / 5 / (4 + z))) * ((1 + E) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (4 + z) ^ 4 / (Q * (4 + z) ^ 2)) := by field_simp
      _ ≤ Real.exp (-(24 / 5 / (4 + z))) * (97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + E * z) * Q / (Q * (4 + z) ^ 2)) := by gcongr
      _ = _ := by field_simp

theorem alg_one {K g z D N B W X : ℝ} (hD : D ≠ 0) (hN : N ≠ 0) (hB : B ≠ 0) :
    K * (2 * g * z / D) / B ^ 2 * (W * X) = 2 * z / (D * N) * X * (K * g * N * (W / B ^ 2)) := by
  field_simp

theorem alg_two {z D N S X : ℝ} (hD : D ≠ 0) (hN : N ≠ 0) :
    2 * z / (D * N) * X * (97 / 100 * (99 / 100) * D * S) = 97 / 100 * (2 * (99 / 100) * z / N * (S * X)) := by
  field_simp

/-- Two letters. -/
theorem rdens_two {g T2 E x h : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ 1 / 3 + 1 / 500) (hE0 : 49 / 100 ≤ E) (hE1 : E ≤ 17 / 10)
    (hT : E ≤ T2) (hT' : T2 ≤ (1 + h) ^ 2 * E) (hx : 6 / 5 ≤ x) (hh0 : 99 / 100 ≤ h) (hh1 : h < 1) (w : ℝ) :
    rdens g T2 E x w ≤ 97 / 100 * dens h (1 + h) x w := by
  have hEp : 0 < E := by linarith
  have ha : 1 ≤ T2 / E := by rwa [le_div_iff₀ hEp, one_mul]
  have ha' : T2 / E ≤ (1 + h) ^ 2 := by rwa [div_le_iff₀ hEp]
  have hz : 0 ≤ w ^ 2 := sq_nonneg w
  have hP := le_PP (show 0 ≤ h by linarith) hh1 w
  unfold rdens dens
  set z := w ^ 2 with hzd
  set B := T2 / E + z with hBd
  have hB : 1 + z ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hg2 : g ^ 2 ≤ (1 / 3 + 1 / 500) ^ 2 := pow_le_pow_left₀ hg0 hg 2
  have h1g : 0 < 1 - g ^ 2 := by nlinarith
  set A0 := (1 + h) ^ 2 + z with hA0
  have hA00 : 0 < A0 := by positivity
  have hA4 : A0 ≤ 4 + z := by nlinarith
  have hA396 : 396 / 100 ≤ A0 := by nlinarith
  have hBA : B ≤ A0 := by linarith
  have hEz : 0 ≤ E * z := by positivity
  have h1 := core_two hE0 hE1 hz hB
  -- from `4 + z` to `A0`
  have h2 : Real.exp (-(24 / 5 / (4 + z))) / (4 + z) ^ 2 ≤ Real.exp (-(24 / 5 / A0)) / A0 ^ 2 := by
    rw [inv_sq_exp (by linarith) (by norm_num), inv_sq_exp hA00 (by norm_num)]
    refine div_le_div_of_nonneg_right (sq_exp_anti (by positivity) (by gcongr) ?_) (by positivity)
    rw [div_le_iff₀ hA00]; linarith
  -- from `6 / 5` to `x`
  have h3 : Real.exp (-(4 * x / B)) ≤ Real.exp (-(24 / 5 / B)) * Real.exp (-((4 * x - 24 / 5) / A0)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (4 * x - 24 / 5) / A0 ≤ (4 * x - 24 / 5) / B := div_le_div_of_nonneg_left (by linarith) hB0 hBA
    have e : 4 * x / B = 24 / 5 / B + (4 * x - 24 / 5) / B := by ring
    rw [e]; linarith
  have h4 : Real.exp (-(4 * x / A0)) = Real.exp (-(24 / 5 / A0)) * Real.exp (-((4 * x - 24 / 5) / A0)) := by
    rw [← Real.exp_add]; congr 1; ring
  set X := Real.exp (-((4 * x - 24 / 5) / A0)) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hs := sqrt_le_half hEp.le
  have hM : 0 < 1 - (1 / 3 + 1 / 500) ^ 2 + E * z := by nlinarith
  set S := Real.exp (-(24 / 5 / A0)) / A0 ^ 2 with hS
  have hS0 : 0 < S := by positivity
  have h5 : (1 + E) / 2 * g * (4 / 3 + z) * (Real.exp (-(24 / 5 / B)) / B ^ 2) ≤ 97 / 100 * (99 / 100) * (1 - g ^ 2 + E * z) * S := by
    calc _ ≤ (1 + E) / 2 * (1 / 3 + 1 / 500) * (4 / 3 + z) * (Real.exp (-(24 / 5 / B)) / B ^ 2) := by gcongr
      _ ≤ _ := h1
      _ ≤ 97 / 100 * (99 / 100) * (1 - (1 / 3 + 1 / 500) ^ 2 + E * z) * S := by gcongr
      _ ≤ _ := by gcongr
  have hD : 0 < 1 - g ^ 2 + E * z := by positivity
  have h6 : 2 * (99 / 100) * z / (4 / 3 + z) ≤ w * PP h w := by
    refine le_trans ?_ hP
    have : h ^ 2 / 3 ≤ 1 / 3 := by nlinarith
    calc _ ≤ 2 * h * z / (4 / 3 + z) := by gcongr
      _ ≤ _ := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  calc _ ≤ (1 + E) / 2 * (2 * g * z / (1 - g ^ 2 + E * z)) / B ^ 2 * (Real.exp (-(24 / 5 / B)) * X) := by gcongr
    _ = 2 * z / ((1 - g ^ 2 + E * z) * (4 / 3 + z)) * X * ((1 + E) / 2 * g * (4 / 3 + z) * (Real.exp (-(24 / 5 / B)) / B ^ 2)) :=
        alg_one hD.ne' (by positivity) hB0.ne'
    _ ≤ 2 * z / ((1 - g ^ 2 + E * z) * (4 / 3 + z)) * X * (97 / 100 * (99 / 100) * (1 - g ^ 2 + E * z) * S) := by gcongr
    _ = 97 / 100 * (2 * (99 / 100) * z / (4 / 3 + z) * (S * X)) := alg_two hD.ne' (by positivity)
    _ ≤ 97 / 100 * (w * PP h w * (S * X)) := by gcongr
    _ = _ := by rw [h4, hS]; ring

/-- A better lower bound for the weight when `h ≤ 1 / 2`. -/
theorem le_PP' {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2) (v : ℝ) : 9 / 10 * (2 * h * v ^ 2 / (1 - h ^ 2 + v ^ 2)) ≤ v * PP h v := by
  have key : ∀ v : ℝ, 0 ≤ v → 9 / 10 * (2 * h * v ^ 2 / (1 - h ^ 2 + v ^ 2)) ≤ v * PP h v := by
    intro v hv
    have h3 : 0 < 1 - h ^ 2 + v ^ 2 := by nlinarith [sq_nonneg v]
    rw [PP_eq h0 (by linarith) hv]
    set t := 2 * h * v / (1 - h ^ 2 + v ^ 2) with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ^ 2 ≤ 1 / 3 := by
      rw [ht, div_pow, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1 - h ^ 2 - v ^ 2), mul_nonneg (sq_nonneg v) (show 0 ≤ 1 - 4 * h ^ 2 by nlinarith)]
    have h4 : 9 / 10 * t ≤ Real.arctan t := by
      refine le_trans ?_ (le_arctan ht0)
      rw [le_div_iff₀ (by positivity)]; nlinarith
    calc _ = v * (9 / 10 * t) := by rw [ht]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hv
  rcases le_total 0 v with h | h
  · exact key v h
  · have := key (-v) (by linarith)
    rw [PP_neg, neg_mul_neg, neg_sq] at this; exact this

/-- The form of the comparison when `h ≤ 1 / 2`. -/
theorem rdens_many {g T2 E x h : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hE : 0 < E) (hT : 0 < T2) (hT' : T2 ≤ (1 + h) ^ 2 * E) (hx : 0 ≤ x)
    (h0 : 0 < h) (h1 : h ≤ 1 / 2)
    (H : ∀ z, 0 ≤ z → (1 + E) / 2 * g * (1 - h ^ 2 + z) * ((1 + h) ^ 2 + z) ^ 2 ≤
      873 / 1000 * h * (1 - g ^ 2 + E * z) * (T2 / E + z) ^ 2) (w : ℝ) :
    rdens g T2 E x w ≤ 97 / 100 * dens h (1 + h) x w := by
  have ha' : T2 / E ≤ (1 + h) ^ 2 := by rwa [div_le_iff₀ hE]
  have ha : 0 < T2 / E := by positivity
  have hz : 0 ≤ w ^ 2 := sq_nonneg w
  have hP := le_PP' h0.le h1 w
  have h2 := H (w ^ 2) hz
  unfold rdens dens
  set z := w ^ 2 with hzd
  have h1g : 0 < 1 - g ^ 2 := by nlinarith
  have h1h : 0 < 1 - h ^ 2 := by nlinarith
  have hs := sqrt_le_half hE.le
  have hA00 : 0 < (1 + h) ^ 2 + z := by positivity
  have h3 : Real.exp (-(4 * x / (T2 / E + z))) ≤ Real.exp (-(4 * x / ((1 + h) ^ 2 + z))) := by
    refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))
  set X := Real.exp (-(4 * x / ((1 + h) ^ 2 + z))) with hX
  set B := T2 / E + z with hB
  have hB0 : 0 < B := by positivity
  set A := (1 + h) ^ 2 + z with hA
  have hD : 0 < 1 - g ^ 2 + E * z := by positivity
  have hD' : 0 < 1 - h ^ 2 + z := by positivity
  calc _ ≤ (1 + E) / 2 * (2 * g * z / (1 - g ^ 2 + E * z)) / B ^ 2 * X := by gcongr
    _ = 2 * z / ((1 - g ^ 2 + E * z) * (1 - h ^ 2 + z) * A ^ 2 * B ^ 2) * X * ((1 + E) / 2 * g * (1 - h ^ 2 + z) * A ^ 2) := by field_simp
    _ ≤ 2 * z / ((1 - g ^ 2 + E * z) * (1 - h ^ 2 + z) * A ^ 2 * B ^ 2) * X * (873 / 1000 * h * (1 - g ^ 2 + E * z) * B ^ 2) := by gcongr
    _ = 97 / 100 * (9 / 10 * (2 * h * z / (1 - h ^ 2 + z)) / A ^ 2 * X) := by field_simp; ring
    _ ≤ _ := by gcongr

theorem cubic {c k al M D E a z : ℝ}
    (h0 : c * (k * al ^ 2) ≤ M * D * a ^ 2) (h1 : c * (al ^ 2 + 2 * (k * al)) ≤ M * (E * a ^ 2 + 2 * a * D))
    (h2 : c * (2 * al + k) ≤ M * (2 * a * E + D)) (h3 : c ≤ M * E) (hz : 0 ≤ z) :
    c * (k + z) * (al + z) ^ 2 ≤ M * (D + E * z) * (a + z) ^ 2 := by
  have e1 := mul_le_mul_of_nonneg_right h1 hz
  have e2 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ z ^ 2 by positivity)
  have e3 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ z ^ 3 by positivity)
  linarith

theorem three_zero {a g : ℝ} (ha : 1 + g ≤ a) (hg : g ≤ 126 / 1000) (ha0 : 0 < a) :
    (1 + a) / 2 * g * (751 / 1000 * (9 / 4) ^ 2) ≤ 435 / 1000 * (984 / 1000) * a ^ 2 := by
  rcases le_total (1126 / 1000) a with h5 | h5
  · have h1 : (1 + a) / 2 * g ≤ (1 + a) / 2 * (126 / 1000) := by gcongr
    have h2 := mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h5)
    calc _ ≤ (1 + a) / 2 * (126 / 1000) * (751 / 1000 * (9 / 4) ^ 2) := by gcongr
      _ ≤ _ := by linarith
  · have h1 : (1 + a) / 2 * g ≤ (1 + a) / 2 * (a - 1) := by gcongr; linarith
    have h2 : a ^ 2 ≤ (1126 / 1000) ^ 2 := by gcongr
    calc _ ≤ (1 + a) / 2 * (a - 1) * (751 / 1000 * (9 / 4) ^ 2) := by gcongr
      _ ≤ _ := by linarith

/-- Three letters. -/
theorem rdens_three {g T2 E x h : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ 126 / 1000) (hE0 : 1 / 2 ≤ E) (hE1 : E ≤ 3)
    (hT : E * (1 + g) ≤ T2) (hTE : E * E ≤ T2) (hT' : T2 ≤ (1 + h) ^ 2 * E) (hx : 0 ≤ x) (h0 : 499 / 1000 ≤ h) (h1 : h ≤ 1 / 2) (w : ℝ) :
    rdens g T2 E x w ≤ 97 / 100 * dens h (1 + h) x w := by
  have hE : 0 < E := by linarith
  refine rdens_many hg0 (by linarith) hE (by nlinarith) hT' hx (by linarith) h1 (fun z hz => ?_) w
  have ha : 1 + g ≤ T2 / E := by rw [le_div_iff₀ hE]; linarith
  have haE : E ≤ T2 / E := by rw [le_div_iff₀ hE]; linarith
  set a := T2 / E
  have ha0 : 0 < a := by linarith
  have hg2 : 984 / 1000 ≤ 1 - g ^ 2 := by nlinarith
  have hal : (1 + h) ^ 2 ≤ 9 / 4 := by nlinarith
  have hk0 : 0 ≤ 1 - h ^ 2 := by nlinarith
  have hk : 1 - h ^ 2 ≤ 751 / 1000 := by nlinarith
  set al := (1 + h) ^ 2
  have hal0 : 0 ≤ al := by positivity
  set k := 1 - h ^ 2
  set D := 1 - g ^ 2
  have m1 : k * al ≤ 751 / 1000 * (9 / 4) := by gcongr
  have m2 : al ^ 2 ≤ (9 / 4) ^ 2 := by gcongr
  have m3 : k * al ^ 2 ≤ 751 / 1000 * (9 / 4) ^ 2 := by gcongr
  have hc : (1 + E) / 2 * g ≤ 63 / 1000 * (1 + E) := by nlinarith
  have hc0 : 0 ≤ (1 + E) / 2 * g := by positivity
  have hM : 435 / 1000 ≤ 873 / 1000 * h := by linarith
  refine cubic (M := 873 / 1000 * h) ?_ ?_ ?_ ?_ hz
  · have h2 : (1 + E) / 2 * g * (k * al ^ 2) ≤ (1 + a) / 2 * g * (751 / 1000 * (9 / 4) ^ 2) := by gcongr
    have h3 : 435 / 1000 * (984 / 1000) * a ^ 2 ≤ 873 / 1000 * h * D * a ^ 2 := by gcongr
    have h4 := three_zero ha hg ha0
    linarith
  · have h2 : (1 + E) / 2 * g * (al ^ 2 + 2 * (k * al)) ≤ 63 / 1000 * (1 + E) * ((9 / 4) ^ 2 + 2 * (751 / 1000 * (9 / 4))) := by gcongr
    have h3 : 435 / 1000 * (E * 1 ^ 2 + 2 * 1 * (984 / 1000)) ≤ 873 / 1000 * h * (E * a ^ 2 + 2 * a * D) := by
      gcongr <;> linarith
    nlinarith
  · have h2 : (1 + E) / 2 * g * (2 * al + k) ≤ 63 / 1000 * (1 + E) * (2 * (9 / 4) + 751 / 1000) := by gcongr
    have h3 : 435 / 1000 * (2 * 1 * E + 984 / 1000) ≤ 873 / 1000 * h * (2 * a * E + D) := by gcongr; linarith
    nlinarith
  · have h3 : 435 / 1000 * E ≤ 873 / 1000 * h * E := by gcongr
    nlinarith

/-- Four letters or more. -/
theorem rdens_four {g T2 E x h : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ 204 / 1000 * h) (hE0 : 1 / 2 ≤ E)
    (hT : E ≤ T2) (hTE : E * E ≤ T2) (hT' : T2 ≤ (1 + h) ^ 2 * E) (hx : 0 ≤ x) (h0 : 0 < h) (h1 : h ≤ 1 / 3) (w : ℝ) :
    rdens g T2 E x w ≤ 97 / 100 * dens h (1 + h) x w := by
  have hE : 0 < E := by linarith
  refine rdens_many hg0 (by linarith) hE (by linarith) hT' hx h0 (by linarith) (fun z hz => ?_) w
  have ha : 1 ≤ T2 / E := by rw [le_div_iff₀ hE]; linarith
  have haE : E ≤ T2 / E := by rw [le_div_iff₀ hE]; linarith
  set a := T2 / E
  have ha0 : 0 < a := by linarith
  have hg2 : 99 / 100 ≤ 1 - g ^ 2 := by nlinarith
  have hal : (1 + h) ^ 2 ≤ 16 / 9 := by nlinarith
  have hk0 : 0 ≤ 1 - h ^ 2 := by nlinarith
  have hk : 1 - h ^ 2 ≤ 1 := by nlinarith
  set al := (1 + h) ^ 2
  have hal0 : 0 ≤ al := by positivity
  set k := 1 - h ^ 2
  set D := 1 - g ^ 2
  have m1 : k * al ≤ 1 * (16 / 9) := by gcongr
  have m2 : al ^ 2 ≤ (16 / 9) ^ 2 := by gcongr
  have m3 : k * al ^ 2 ≤ 1 * (16 / 9) ^ 2 := by gcongr
  have hc : (1 + E) / 2 * g ≤ h * (102 / 1000 * (1 + E)) := by nlinarith
  have hc0 : 0 ≤ (1 + E) / 2 * g := by positivity
  refine cubic (M := 873 / 1000 * h) ?_ ?_ ?_ ?_ hz
  · have h2 : (1 + E) / 2 * g * (k * al ^ 2) ≤ h * (102 / 1000 * (1 + E)) * (1 * (16 / 9) ^ 2) := by gcongr
    have h3 : 873 / 1000 * h * (99 / 100) * a ^ 2 ≤ 873 / 1000 * h * D * a ^ 2 := by gcongr
    have h4 : h * (102 / 1000 * (1 + E) * (16 / 9) ^ 2) ≤ h * (873 / 1000 * (99 / 100) * a ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ h0.le; nlinarith
    linarith
  · have h2 : (1 + E) / 2 * g * (al ^ 2 + 2 * (k * al)) ≤ h * (102 / 1000 * (1 + E)) * ((16 / 9) ^ 2 + 2 * (1 * (16 / 9))) := by gcongr
    have h3 : 873 / 1000 * h * (E * 1 ^ 2 + 2 * 1 * (99 / 100)) ≤ 873 / 1000 * h * (E * a ^ 2 + 2 * a * D) := by gcongr
    have h4 : h * (102 / 1000 * (1 + E) * ((16 / 9) ^ 2 + 2 * (1 * (16 / 9)))) ≤ h * (873 / 1000 * (E * 1 ^ 2 + 2 * 1 * (99 / 100))) := by
      refine mul_le_mul_of_nonneg_left ?_ h0.le; nlinarith
    linarith
  · have h2 : (1 + E) / 2 * g * (2 * al + k) ≤ h * (102 / 1000 * (1 + E)) * (2 * (16 / 9) + 1) := by gcongr
    have h3 : 873 / 1000 * h * (2 * 1 * E + 99 / 100) ≤ 873 / 1000 * h * (2 * a * E + D) := by gcongr
    have h4 : h * (102 / 1000 * (1 + E) * (2 * (16 / 9) + 1)) ≤ h * (873 / 1000 * (2 * 1 * E + 99 / 100)) := by
      refine mul_le_mul_of_nonneg_left ?_ h0.le; nlinarith
    linarith
  · have h4 : h * (102 / 1000 * (1 + E)) ≤ h * (873 / 1000 * E) := by
      refine mul_le_mul_of_nonneg_left ?_ h0.le; nlinarith
    linarith

end LittThreshold
