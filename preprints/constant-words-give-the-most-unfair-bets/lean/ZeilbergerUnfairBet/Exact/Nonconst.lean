import ZeilbergerUnfairBet.Exact.Rivals

/-!
# The bets without a constant word are far from the best one, at every time
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

variable {g h T2 E S x : ℝ}

theorem T_lower (hS : 0 < S) (hE1 : 49 / 100 * S ≤ E) (hE2 : E ≤ S) (hT : E * (2 * S - E) ≤ T2) : E * S ^ 2 ≤ T2 * Real.sqrt T2 := by
  have hE0 : 0 < E := by nlinarith
  have h0 : 0 < E * (2 * S - E) := mul_pos hE0 (by linarith)
  have hT0 : 0 < T2 := h0.trans_le hT
  have hTs : Real.sqrt T2 ^ 2 = T2 := Real.sq_sqrt hT0.le
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  have h1 : (E * (2 * S - E)) ^ 3 ≤ T2 ^ 3 := pow_le_pow_left₀ h0.le hT 3
  have h2 : S ^ 4 ≤ E * (2 * S - E) ^ 3 := by
    obtain ⟨D, rfl⟩ : ∃ D, E = S - D := ⟨S - E, by ring⟩
    have d0 : 0 ≤ D := by linarith
    have d1 : D ≤ 51 / 100 * S := by linarith
    have d2 : D ^ 2 ≤ (51 / 100 * S) ^ 2 := pow_le_pow_left₀ d0 d1 2
    have d3 : D ^ 3 ≤ (51 / 100 * S) ^ 3 := pow_le_pow_left₀ d0 d1 3
    have e : (S - D) * (2 * S - (S - D)) ^ 3 = S ^ 4 + D * (2 * S ^ 3 - 2 * S * D ^ 2 - D ^ 3) := by ring
    rw [e]
    have : 0 ≤ 2 * S ^ 3 - 2 * S * D ^ 2 - D ^ 3 := by
      have := mul_le_mul_of_nonneg_left d2 hS.le
      have : 0 < S ^ 3 := by positivity
      nlinarith
    have := mul_nonneg d0 this
    linarith
  calc (E * S ^ 2) ^ 2 = E ^ 2 * S ^ 4 := by ring
    _ ≤ E ^ 2 * (E * (2 * S - E) ^ 3) := by gcongr
    _ = (E * (2 * S - E)) ^ 3 := by ring
    _ ≤ T2 ^ 3 := h1
    _ = (T2 * Real.sqrt T2) ^ 2 := by rw [mul_pow, hTs]; ring

/-- The two terms of the ratio. -/
noncomputable def rho (g h T : ℝ) : ℝ := g * (1 + h) / (h * T) + g * h * T / (3 * (1 + h) * (1 - g ^ 2))

/-- At a time that is not later. -/
theorem gap_far (hh0 : 0 ≤ h) (hh1 : h < 1) {ρ e E' c : ℝ} (hρ : 0 ≤ ρ) (hE' : 0 < E') (hx : 0 < x) (he : E' ≤ e) (hc : ρ * e ≤ c * E') :
    ρ * gap h (1 + h) (x * e) ≤ c * gap h (1 + h) (x * E') := by
  have h1 := gap_div hh0 hh1 (y := x * E') (y' := x * e) (by positivity) (by gcongr)
  have h2 := gap_nonneg hh0 hh1 (y := x * E') (by positivity)
  have h3 : E' * gap h (1 + h) (x * e) ≤ e * gap h (1 + h) (x * E') := by
    refine le_of_mul_le_mul_left ?_ hx
    linarith
  refine le_of_mul_le_mul_left ?_ hE'
  calc _ = ρ * (E' * gap h (1 + h) (x * e)) := by ring
    _ ≤ ρ * (e * gap h (1 + h) (x * E')) := by gcongr
    _ = ρ * e * gap h (1 + h) (x * E') := by ring
    _ ≤ c * E' * gap h (1 + h) (x * E') := by gcongr
    _ = _ := by ring

theorem gap_near (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 2) {ρ e E' c : ℝ} (hρ : 0 ≤ ρ) (he0 : 0 < e) (hx : 0 < x) (he : e ≤ E') (hc : ρ * E' ≤ c * e) :
    ρ * gap h (1 + h) (x * e) ≤ c * gap h (1 + h) (x * E') := by
  have h1 := gap_mul hh0 hh1 (y := x * e) (y' := x * E') (by positivity) (by gcongr)
  have hE' : 0 < E' := he0.trans_le he
  have h2 := gap_nonneg hh0 (by linarith) (y := x * E') (by positivity)
  have h3 : e * gap h (1 + h) (x * e) ≤ E' * gap h (1 + h) (x * E') := by
    refine le_of_mul_le_mul_left ?_ hx
    linarith
  refine le_of_mul_le_mul_left ?_ he0
  calc _ = ρ * (e * gap h (1 + h) (x * e)) := by ring
    _ ≤ ρ * (E' * gap h (1 + h) (x * E')) := by gcongr
    _ = ρ * E' * gap h (1 + h) (x * E') := by ring
    _ ≤ c * e * gap h (1 + h) (x * E') := by gcongr
    _ = _ := by ring

/-- Three letters or more. -/
theorem gap_three (hg0 : 0 < g) (hh1 : h ≤ 1 / 2) (hgh : g ≤ 26 / 100 * h) (hS : 1 + g ≤ S) (hS1 : S ≤ 1 + h) (hE1 : 65 / 100 * S ≤ E)
    (hE2 : E ≤ S) (hT : E * (2 * S - E) ≤ T2) (hT2 : T2 ≤ S ^ 2) {E' : ℝ} (e1 : 1 ≤ E') (e2 : E' ≤ 1 + h) (hx : 0 < x) :
    gap g (Real.sqrt T2) (x * E) ≤ 9 / 10 * gap h (1 + h) (x * E') := by
  have hh0 : 0 < h := by linarith
  have h1 : 0 < 1 + h := by linarith
  have hS0 : 0 < S := by linarith
  have hE0 : 0 < E := by nlinarith
  have hT0 : 0 < T2 := (mul_pos hE0 (by linarith)).trans_le hT
  have hTp : 0 < Real.sqrt T2 := Real.sqrt_pos.2 hT0
  have hTs : Real.sqrt T2 ^ 2 = T2 := Real.sq_sqrt hT0.le
  have hTS : Real.sqrt T2 ≤ S := Real.sqrt_le_iff.2 ⟨hS0.le, hT2⟩
  have hET : E ≤ Real.sqrt T2 := Real.le_sqrt_of_sq_le (by nlinarith)
  have hlow := T_lower hS0 (by linarith) hE2 hT
  have ha : 98 / 100 ≤ 1 - g ^ 2 := by nlinarith
  have hgg : g * h ≤ 65 / 1000 := by nlinarith
  have hgg0 : 0 < g * h := by positivity
  refine (gap_gen hg0 (by linarith) (by linarith) hT0 (hT2.trans (pow_le_pow_left₀ hS0.le hS1 2)) hE0.le hx.le).trans ?_
  set T := Real.sqrt T2
  have hρ : 0 ≤ g * (1 + h) / (h * T) + g * h * T / (3 * (1 + h) * (1 - g ^ 2)) := by
    have : 0 < 1 - g ^ 2 := by linarith
    positivity
  have ha0 : 0 < 1 - g ^ 2 := by linarith
  set e := (1 + h) ^ 2 * E / T2 with he
  have he0 : 0 < e := by positivity
  rcases le_total E' e with hc | hc
  · refine gap_far hh0.le (by linarith) hρ (by linarith) hx hc ?_
    have b1 : g * (1 + h) / (h * T) * e = g * (1 + h) ^ 3 / h * (E / (T2 * T)) := by rw [he]; field_simp
    have b2 : E / (T2 * T) ≤ 1 / S ^ 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have b3 : g * (1 + h) ^ 3 / h * (1 / S ^ 2) ≤ 76 / 100 := by
      rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      have c1 : (1 + g) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) hS 2
      have c2 : (1 + h) ^ 3 ≤ 1 + 19 / 4 * h := by nlinarith [mul_nonneg hh0.le (by linarith : 0 ≤ 1 / 2 - h), mul_nonneg (sq_nonneg h) (by linarith : 0 ≤ 1 / 2 - h)]
      have c3 : g * (1 + h) ^ 3 ≤ g * (1 + 19 / 4 * h) := by gcongr
      have c4 : 76 / 100 * (h * (1 + g) ^ 2) ≤ 76 / 100 * (h * S ^ 2) := by gcongr
      have c5 : g * h ≤ 1 / 2 * g := by nlinarith
      nlinarith
    have b4 : g * h * T / (3 * (1 + h) * (1 - g ^ 2)) * e = g * h * (1 + h) / (3 * (1 - g ^ 2)) * (E / T) := by
      rw [he, ← hTs]; field_simp
    have b5 : E / T ≤ 1 := (div_le_one hTp).2 hET
    have b6 : g * h * (1 + h) / (3 * (1 - g ^ 2)) ≤ 5 / 100 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have b7 : g * (1 + h) ^ 3 / h * (E / (T2 * T)) ≤ g * (1 + h) ^ 3 / h * (1 / S ^ 2) := by gcongr
    have b8 : g * h * (1 + h) / (3 * (1 - g ^ 2)) * (E / T) ≤ 5 / 100 * 1 := by gcongr
    rw [add_mul, b1, b4]; linarith
  · refine gap_near hh0.le hh1 hρ he0 hx hc ?_
    refine (mul_le_mul_of_nonneg_left e2 hρ).trans ?_
    have b1 : g * (1 + h) / (h * T) * (1 + h) = g / h * (T / E) * e := by rw [he, ← hTs]; field_simp
    have b2 : T / E ≤ 100 / 65 := by rw [div_le_iff₀ hE0]; linarith
    have b3 : g / h ≤ 26 / 100 := by rw [div_le_iff₀ hh0]; exact hgh
    have b4 : g * h * T / (3 * (1 + h) * (1 - g ^ 2)) * (1 + h) = g * h / (3 * (1 - g ^ 2)) * (T / E) * (T2 / (1 + h) ^ 2) * e := by
      rw [he]; field_simp
    have b5 : T2 / (1 + h) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hT2.trans (pow_le_pow_left₀ hS0.le hS1 2)
    have b6 : g * h / (3 * (1 - g ^ 2)) ≤ 3 / 100 := by rw [div_le_iff₀ (by positivity)]; linarith
    have b7 : g / h * (T / E) ≤ 26 / 100 * (100 / 65) := by gcongr
    have b8 : g * h / (3 * (1 - g ^ 2)) * (T / E) * (T2 / (1 + h) ^ 2) ≤ 3 / 100 * (100 / 65) * 1 := by gcongr
    rw [add_mul, b1, b4, ← add_mul]
    gcongr; linarith

set_option maxHeartbeats 1600000 in
/-- Two letters. -/
theorem gap_two {V : ℝ} (hg0 : 0 < g) (hh : 999 / 1000 ≤ h) (hh1 : h < 1) (hgV : g ≤ V) (hV : V ≤ 3336 / 10000) (hS : 1 + V ≤ S) (hS1 : S ≤ 16672 / 10000)
    (hE1 : 499 / 1000 * S ≤ E) (hE3 : 4998 / 10000 * (1 + V) ≤ E) (hE2 : E ≤ S) (hT : E * (2 * S - E) ≤ T2) (hT2 : T2 ≤ S ^ 2) (hx : 0 < x) :
    ∃ E', (E' = 1 ∨ E' = 3 / 2 ∨ E' = 1 + h) ∧ gap g (Real.sqrt T2) (x * E) ≤ 95 / 100 * gap h (1 + h) (x * E') := by
  have hh0 : 0 < h := by linarith
  have h1 : 0 < 1 + h := by linarith
  have hS0 : 0 < S := by linarith
  have hE0 : 0 < E := by nlinarith
  have hT0 : 0 < T2 := (mul_pos hE0 (by linarith)).trans_le hT
  have hTp : 0 < Real.sqrt T2 := Real.sqrt_pos.2 hT0
  have hTs : Real.sqrt T2 ^ 2 = T2 := Real.sq_sqrt hT0.le
  have hTS : Real.sqrt T2 ≤ S := Real.sqrt_le_iff.2 ⟨hS0.le, hT2⟩
  have hET : E ≤ Real.sqrt T2 := Real.le_sqrt_of_sq_le (by nlinarith)
  have hlow := T_lower hS0 (by linarith) hE2 hT
  have ha : 888 / 1000 ≤ 1 - g ^ 2 := by nlinarith
  have ha0 : 0 < 1 - g ^ 2 := by linarith
  have hT3 : T2 ≤ (1 + h) ^ 2 := hT2.trans (pow_le_pow_left₀ hS0.le (by linarith) 2)
  have hgg := gap_gen hg0 (by linarith) hh1 hT0 hT3 hE0.le hx.le
  set T := Real.sqrt T2
  have hρ : 0 ≤ g * (1 + h) / (h * T) + g * h * T / (3 * (1 + h) * (1 - g ^ 2)) := by positivity
  set e := (1 + h) ^ 2 * E / T2 with he
  have he0 : 0 < e := by positivity
  -- the second term
  have s1 : g * h * T / (3 * (1 + h) * (1 - g ^ 2)) ≤ 105 / 1000 := by
    rw [div_le_iff₀ (by positivity)]
    have : g * T ≤ 3336 / 10000 * (16672 / 10000) := by gcongr <;> linarith
    have k1 : g * h * T ≤ (3336 / 10000 * (16672 / 10000)) * h := by nlinarith
    nlinarith
  have s2 : g * (1 + h) / (h * T) ≤ 2002 / 1000 * (g / T) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hTp]
    have : 1 + h ≤ 2002 / 1000 * h := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ g * T)]
  rcases le_total (1 + h) e with hc | hc
  · refine ⟨1 + h, Or.inr (Or.inr rfl), hgg.trans (gap_far hh0.le hh1 hρ h1 hx hc ?_)⟩
    have b1 : g * (1 + h) / (h * T) * e = g * (1 + h) ^ 2 / h * (E / (T2 * T)) * (1 + h) := by rw [he]; field_simp
    have b2 : E / (T2 * T) ≤ 1 / S ^ 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have b3 : g * (1 + h) ^ 2 / h * (1 / S ^ 2) ≤ 76 / 100 := by
      rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      have c1 : (1 + g) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have c2 : (1 + h) ^ 2 ≤ 4004 / 1000 * h := by nlinarith
      have c3 : g * (1 + h) ^ 2 ≤ g * (4004 / 1000 * h) := by gcongr
      have c4 : 76 / 100 * (h * (1 + g) ^ 2) ≤ 76 / 100 * (h * S ^ 2) := by gcongr
      have c5 : g * (4004 / 1000) ≤ 76 / 100 * (1 + g) ^ 2 := by nlinarith [sq_nonneg (g - 3336 / 10000)]
      have c6 := mul_le_mul_of_nonneg_right c5 hh0.le
      linarith
    have b4 : g * h * T / (3 * (1 + h) * (1 - g ^ 2)) * e = g * h / (3 * (1 - g ^ 2)) * (E / T) * (1 + h) := by
      rw [he, ← hTs]; field_simp
    have b5 : E / T ≤ 1 := (div_le_one hTp).2 hET
    have b6 : g * h / (3 * (1 - g ^ 2)) ≤ 13 / 100 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have b7 : g * (1 + h) ^ 2 / h * (E / (T2 * T)) ≤ g * (1 + h) ^ 2 / h * (1 / S ^ 2) := by gcongr
    have b8 : g * h / (3 * (1 - g ^ 2)) * (E / T) ≤ 13 / 100 * 1 := by gcongr
    rw [add_mul, b1, b4, ← add_mul]
    gcongr; linarith
  rcases le_total (3 / 2) e with hc2 | hc2
  · refine ⟨3 / 2, Or.inr (Or.inl rfl), hgg.trans (gap_far hh0.le hh1 hρ (by norm_num) hx hc2 ?_)⟩
    have b1 : (86 / 100 * (1 + g)) ^ 2 ≤ T2 := by
      have c1 : 7489 / 10000 * S ^ 2 ≤ E * (2 * S - E) := by nlinarith [mul_nonneg (by linarith : 0 ≤ E - 499 / 1000 * S) (by linarith : 0 ≤ 1501 / 1000 * S - E), sq_nonneg S]
      have c2 : (1 + g) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith
    have b2 : 86 / 100 * (1 + g) ≤ T := Real.le_sqrt_of_sq_le b1
    have b3 : g / T ≤ 2909 / 10000 := by rw [div_le_iff₀ hTp]; linarith
    refine (mul_le_mul (b := 688 / 1000) (d := 2) (by linarith) (by linarith) he0.le (by norm_num)).trans (by norm_num)
  · have b0 : 1 ≤ e := by
      rw [he, one_le_div hT0]
      have c1 : S ^ 2 ≤ 16672 / 10000 * S := by nlinarith
      have c2 : 399 / 100 ≤ (1 + h) ^ 2 := by nlinarith
      nlinarith
    refine ⟨1, Or.inl rfl, hgg.trans (gap_far hh0.le hh1 hρ one_pos hx b0 ?_)⟩
    have b1 : 133 / 100 * (1 + V) ≤ T2 := by
      rw [he, div_le_iff₀ hT0] at hc2
      have c2 : 3996 / 1000 ≤ (1 + h) ^ 2 := by nlinarith
      have c3 := mul_le_mul_of_nonneg_right c2 hE0.le
      linarith
    have b2 : (g / T) ^ 2 ≤ (251 / 1000) ^ 2 := by
      rw [div_pow, hTs, div_le_iff₀ hT0]
      nlinarith
    have b3 : g / T ≤ 251 / 1000 := (sq_le_sq₀ (by positivity) (by norm_num)).1 b2
    refine (mul_le_mul (b := 608 / 1000) (d := 3 / 2) (by linarith) hc2 he0.le (by norm_num)).trans (by norm_num)

end LittExact
