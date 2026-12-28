import ZeilbergerUnfairBet.Threshold.Tie
import ZeilbergerUnfairBet.Threshold.Ratio
import ZeilbergerUnfairBet.Threshold.Uniform

/-!
# Every rival is below the conjectured bet
-/

open Filter Topology

namespace LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q}

theorem tW_bounds (hE : 0 < eW l A B) :
    eW l A B * (1 + vv l A A + vv l B B) ≤ tW l A B ∧ tW l A B ≤ (1 + vv l A A + vv l B B) ^ 2 ∧
      eW l A B ≤ 1 + vv l A A + vv l B B := by
  have hU := vv_nonneg l A A
  have hV := vv_nonneg l B B
  have hP := vv_nonneg l B A
  have hQ := vv_nonneg l A B
  unfold eW tW at *
  refine ⟨?_, ?_, by linarith⟩
  · nlinarith [sq_nonneg (vv l B A - vv l A B), mul_nonneg hE.le (add_nonneg hP hQ)]
  · nlinarith [mul_nonneg hP hQ]

omit [NeZero q] in
theorem quot_le {y G : ℝ} (h1 : y ≤ 1 / 2) (e1 : (1 + G) * (1 - y) = 1) : (1 + y) * (1 + 2 * G - y) ≤ (1 + G) ^ 2 := by
  have h1y : 0 < 1 - y := by linarith
  have e4 : (1 + y) * (1 + 2 * G - y) * (1 - y) ^ 2 = (1 - y ^ 2) * (1 + y ^ 2) := by
    have : (1 + 2 * G - y) * (1 - y) = 1 + y ^ 2 := by linarith
    calc _ = (1 + y) * (1 - y) * ((1 + 2 * G - y) * (1 - y)) := by ring
      _ = _ := by rw [this]; ring
  have e5 : (1 + G) ^ 2 * (1 - y) ^ 2 = 1 := by rw [← mul_pow, e1, one_pow]
  refine le_of_mul_le_mul_right ?_ (show 0 < (1 - y) ^ 2 by positivity)
  rw [e4, e5]; nlinarith [sq_nonneg (y ^ 2)]

/-- The words that are not a conjectured pair, for `g > 0` and a constant word. -/
theorem const_le {δ e t G : ℝ} {c : Fin q} {m : ℕ} (hq : 2 ≤ q) (hl : 2 ≤ l) (hm : 2 * m ≤ l) (ht : ((1:ℝ) / 2) ^ m = t)
    (hG : G = 1 / ((q:ℝ) - 1)) (he : G - e ≤ Gl q l) (hhG : Gl q l < G) (hδ : 4 * e + 8 * t ≤ δ)
    (hB : ∀ i < l, B i = c) (h1 : ¬ Shift l B A 1) (h2 : ¬ Shift l A B 1) (hg : 0 < gW l A B) :
    1 ≤ eW l A B ∧ ∃ ρ, 1 + (q:ℝ)⁻¹ - δ ≤ ρ ∧ ∀ x, 0 ≤ x →
      gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) ≤ gap (Gl q l) (1 + Gl q l) (x * ρ) := by
  have hU := vv_nonneg l A A
  have hP := vv_nonneg l B A
  have hQ := vv_nonneg l A B
  have hV := vv_const (q := q) hB
  have hh1 := Gl_lt_one hq l
  obtain ⟨c1, c2⟩ := const_exact hq hB (A := A)
  have ht0 : 0 < t := by rw [← ht]; positivity
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hE : 1 ≤ eW l A B := by unfold eW; rw [hV]; linarith
  have h3 : ¬ Shift l A A 1 := by
    intro h
    have : vv l A A = Gl q l := vv_full fun s _ _ => by have := shift_mul h s; rwa [one_mul] at this
    unfold gW at hg; rw [this, hV] at hg; linarith
  have hr := const_rival hq hl hm hB h1 h2 h3
  rw [ht] at hr
  have hgd : gW l A B = Gl q l - vv l A A := by unfold gW; rw [hV]
  have hh0 : 0 < Gl q l := by linarith
  have hT1 : (1 + gW l A B) ^ 2 ≤ tW l A B := by
    rw [hgd]; unfold tW; rw [hV]
    nlinarith
  have hT2 : tW l A B ≤ (1 + vv l A A + Gl q l) ^ 2 := by
    unfold tW; rw [hV]; nlinarith [mul_nonneg hP hQ]
  refine ⟨hE, (1 + Gl q l) ^ 2 * eW l A B / tW l A B, ?_, fun x hx =>
    gap_le_gap hU hgd hh0 hh1.le hg.le hT1 hT2 (by linarith) hx⟩
  set h := Gl q l
  set U := vv l A A
  set E := eW l A B
  have hT0 : 0 < tW l A B := lt_of_lt_of_le (by positivity) hT1
  have hS : 0 < 1 + U + h := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hT0 hT2)
  rw [le_div_iff₀ (by positivity)]
  set y := (q:ℝ)⁻¹ with hy
  obtain ⟨hy0, hy1⟩ := inv_bounds hq
  rw [← hy] at hy0 hy1
  have he0 : 0 < e := by linarith
  rcases hr with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · have b1 : (1 + U + h) ^ 2 ≤ (1 + h) ^ 2 * (1 + t) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS.le (by nlinarith) 2
    have b2 : (1 + y - δ) * (1 + t) ^ 2 ≤ 1 + y - t := by
      have : (1 + y - δ) * (1 + t) ^ 2 ≤ (1 + y - 8 * t) * (1 + t) ^ 2 := by gcongr; linarith
      nlinarith [mul_pos ht0 ht0, mul_pos ht0 hy0, mul_pos (mul_pos ht0 ht0) ht0]
    rcases le_total 0 (1 + y - δ) with b3 | b3
    · calc _ ≤ (1 + y - δ) * ((1 + h) ^ 2 * (1 + t) ^ 2) := by gcongr
        _ = (1 + h) ^ 2 * ((1 + y - δ) * (1 + t) ^ 2) := by ring
        _ ≤ (1 + h) ^ 2 * E := by gcongr; linarith
    · have : (1 + y - δ) * (1 + U + h) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg b3 (by positivity)
      have : 0 ≤ (1 + h) ^ 2 * E := by positivity
      linarith
  · -- the period of `A` is short
    have hyG : y * (1 + G) = G := by rw [hy, hG]; have : (q:ℝ) - 1 ≠ 0 := by linarith
                                     field_simp; ring
    have b1 : (1 + y) * (1 + 2 * G - y) ≤ (1 + G) ^ 2 := by
      have e1 : (1 + G) * (1 - y) = 1 := by linarith
      have h1y : 0 < 1 - y := by linarith
      exact quot_le hy1 e1
    have b2 : (1 + y - 4 * e) * (1 + U + h) ≤ (1 + h) ^ 2 := by
      have c1 : (1 + y) * (1 + U + h) ≤ (1 + y) * (1 + 2 * G - y) := by gcongr; linarith
      have c2 : (1 + G) ^ 2 ≤ (1 + h) ^ 2 + 4 * e := by
        have hG1 : G ≤ 1 := by rw [hG, div_le_one (by linarith)]; linarith
        have : (G - h) * (2 + G + h) ≤ e * 4 := mul_le_mul (by linarith) (by linarith) (by linarith) he0.le
        linarith
      have c3 : 4 * e * 1 ≤ 4 * e * (1 + U + h) := by gcongr; linarith
      linarith
    have b3 : (1 + h) ^ 2 ≤ 4 := by nlinarith
    have b4 : (1 + y - δ) * (1 + U + h) ^ 2 ≤ (1 + y - 4 * e - 8 * t) * (1 + U + h) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have b5 : (1 + y - 4 * e) * (1 + U + h) * (1 + U + h) ≤ (1 + h) ^ 2 * (1 + U + h) := by gcongr
    have b6 : (1 + h) ^ 2 * (1 + h + U - 2 * t) ≤ (1 + h) ^ 2 * E := by gcongr
    have b7 : t ≤ t * (1 + U + h) ^ 2 := by
      exact le_mul_of_one_le_right ht0.le (one_le_pow₀ (by linarith))
    have b8 : (1 + h) ^ 2 * t ≤ 4 * t := by gcongr
    linarith

omit [NeZero q] in
theorem four_aux {G h y U V E t : ℝ} (hG0 : 0 < G) (hG3 : G ≤ 1 / 3) (he : G * (999 / 1000) ≤ h) (htG : t ≤ G / 10000)
    (ht0 : 0 < t) (hh0 : 0 < h) (hy4 : y ≤ 1 / 4) (hyG : y * (1 + G) = G) (hU : 0 ≤ U) (hV0 : 0 ≤ V) (hUV : U ≤ V)
    (v1 : V ≤ 204 / 1000 * h) (hhG : h < G) (hE : (1 - y) * (1 + V) + U - 2 * t ≤ E) :
    (1 + U + V) ^ 2 ≤ (1 + h) ^ 2 * E := by
  have c0 : 1 + 199 / 100 * G ≤ (1 + h) ^ 2 := by nlinarith [sq_nonneg h]
  have c1 : 1 + 73 / 100 * G ≤ (1 + 199 / 100 * G) * (1 - y) := by
    have : (1 + G) * (1 - y) = 1 := by linarith
    have h2 : (1 + 199 / 100 * G) * (1 - y) = 1 + 99 / 100 * G * (1 - y) := by linarith
    have h3 : 99 / 100 * G * (3 / 4) ≤ 99 / 100 * G * (1 - y) := by gcongr; linarith
    rw [h2]; linarith
  have c2 : (1 + 199 / 100 * G) * ((1 - y) * (1 + V) + U - 2 * t) ≤ (1 + h) ^ 2 * E := by
    have h3 : (1 - y) * 1 ≤ (1 - y) * (1 + V) := by gcongr <;> linarith
    have : 0 ≤ (1 - y) * (1 + V) + U - 2 * t := by linarith
    exact mul_le_mul c0 hE this (by positivity)
  have c3 : (1 + U + V) ^ 2 ≤ (1 + U + V) * (1 + 41 / 100 * G) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have c4 : (1 + 73 / 100 * G) * (1 + V) ≤ (1 + 199 / 100 * G) * (1 - y) * (1 + V) := by gcongr
  have c5 : (1 + 199 / 100 * G) * t ≤ 2 * t := by gcongr; linarith
  have c6 := mul_nonneg hU hG0.le
  have c7 := mul_nonneg hV0 hG0.le
  linarith

/-- The pairs without a constant word and with `g` not small. -/
theorem nonconst_le {t G x : ℝ} (hq : 2 ≤ q) (ht0 : 0 < t)
    (hG : G = 1 / ((q:ℝ) - 1)) (he : G * (999 / 1000) ≤ Gl q l) (htG : t ≤ G / 10000)
    (hV : vv l B B ≤ ((q:ℝ)⁻¹) ^ 2 * (1 + vv l B B) + t)
    (hE : (1 - (q:ℝ)⁻¹) * (1 + vv l B B) + vv l A A - 2 * t ≤ eW l A B) (hg : 0 < gW l A B)
    (hx0 : 0 ≤ x) (hx : q = 2 → 6 / 5 ≤ x) :
    gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) ≤ 97 / 100 * gap (Gl q l) (1 + Gl q l) x := by
  have hU := vv_nonneg l A A
  have hV0 := vv_nonneg l B B
  have hh1 := Gl_lt_one hq l
  have hhG : Gl q l < G := by rw [hG]; exact Gl_lt hq l
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hG0 : 0 < G := by rw [hG]; exact div_pos one_pos (by linarith)
  have hG1 : G ≤ 1 := by rw [hG, div_le_one (by linarith)]; linarith
  have hgV : gW l A B ≤ vv l B B := by unfold gW; linarith
  have hgS : 1 + gW l A B ≤ 1 + vv l A A + vv l B B := by unfold gW; linarith
  have hUV : vv l A A ≤ vv l B B := by unfold gW at hg; linarith
  obtain ⟨hy0, hy1⟩ := inv_bounds hq
  have hEp : 0 < eW l A B := by nlinarith
  obtain ⟨t1, t2, t3⟩ := tW_bounds hEp
  set h := Gl q l
  set U := vv l A A
  set V := vv l B B
  set E := eW l A B
  set g := gW l A B
  set T := tW l A B
  set y := (q:ℝ)⁻¹ with hy
  have hS : 1 ≤ 1 + U + V := by linarith
  have hET : E ≤ T := by nlinarith
  have hEE : E * E ≤ T := by nlinarith
  have hEg : E * (1 + g) ≤ T := le_trans (by gcongr) t1
  have hT0 : 0 < T := by linarith
  rcases Nat.lt_or_ge q 4 with hq4 | hq4
  · obtain rfl | rfl : q = 2 ∨ q = 3 := by omega
    · -- two letters
      have hyv : y = 1 / 2 := by rw [hy]; norm_num
      have hGv : G = 1 := by rw [hG]; norm_num
      rw [hyv] at hV hE
      rw [hGv] at he htG
      have v1 : V ≤ 1 / 3 + 1 / 5000 := by linarith
      refine gap_le_of_dens hg.le (by linarith) hT0 hEp hx0 (by linarith) hh1
        (rdens_two hg.le (by linarith) (by linarith) (by linarith) hET ?_ (hx rfl) (by linarith) hh1)
      refine t2.trans ?_
      have a1 : 396 / 100 ≤ (1 + h) ^ 2 := by nlinarith
      calc (1 + U + V) ^ 2 = (1 + U + V) * (1 + U + V) := by ring
        _ ≤ (1 + U + V) * (167 / 100) := by gcongr; linarith
        _ ≤ 396 / 100 * E := by linarith
        _ ≤ _ := by gcongr
    · -- three letters
      have hyv : y = 1 / 3 := by rw [hy]; norm_num
      have hGv : G = 1 / 2 := by rw [hG]; norm_num
      rw [hyv] at hV hE
      rw [hGv] at he htG hhG
      have v1 : V ≤ 126 / 1000 := by linarith
      refine gap_le_of_dens hg.le (by linarith) hT0 hEp hx0 (by linarith) hh1
        (rdens_three hg.le (by linarith) (by linarith) (by linarith) hEg hEE ?_ hx0 (by linarith) hhG.le)
      refine t2.trans ?_
      have a1 : 224 / 100 ≤ (1 + h) ^ 2 := by nlinarith
      calc (1 + U + V) ^ 2 = (1 + U + V) * (1 + U + V) := by ring
        _ ≤ (1 + U + V) * (126 / 100) := by gcongr; linarith
        _ ≤ 224 / 100 * E := by linarith
        _ ≤ _ := by gcongr
  · -- four letters or more
    have hq4' : (4:ℝ) ≤ q := by exact_mod_cast hq4
    have hG3 : G ≤ 1 / 3 := by rw [hG]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hyG : y * (1 + G) = G := by rw [hy, hG]; have : (q:ℝ) - 1 ≠ 0 := by linarith
                                     field_simp; ring
    have hy4 : y ≤ 1 / 4 := by rw [hy, one_div]; exact inv_anti₀ (by norm_num) hq4'
    have v1 : V ≤ 204 / 1000 * h := by
      have a1 : V * (1 - y ^ 2) ≤ y ^ 2 + t := by linarith
      have a2 : y ^ 2 ≤ G / 5 * (1 - y ^ 2) := by
        -- `y ^ 2 / (1 - y ^ 2) = G y / (1 + y)`
        have b1 : y = G * (1 - y) := by linarith
        have b3 : y ^ 2 = G * (1 - y) * y := by rw [← b1]; ring
        have b4 : G * (1 - y) * y ≤ G * (1 - y) * ((1 + y) / 5) := by
          have : 0 ≤ 1 - y := by linarith
          gcongr; linarith
        linarith
      have a6 : y ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hy0.le hy4 2
      have a3 : 15 / 16 ≤ 1 - y ^ 2 := by linarith
      have a7 : 2 * t * (15 / 16) ≤ 2 * t * (1 - y ^ 2) := by gcongr
      have a4 : V * (1 - y ^ 2) ≤ (G / 5 + 2 * t) * (1 - y ^ 2) := by linarith
      have a5 := le_of_mul_le_mul_right a4 (by linarith)
      linarith
    refine gap_le_of_dens hg.le (by linarith) hT0 hEp hx0 (by linarith) hh1
      (rdens_four hg.le (by linarith) ?_ hET hEE ?_ hx0 (by linarith) (by linarith))
    · have : (1 - y) * 1 ≤ (1 - y) * (1 + V) := by gcongr <;> linarith
      linarith
    · exact t2.trans (four_aux hG0 hG3 he htG ht0 (by linarith) hy4 hyG hU hV0 hUV v1 hhG hE)

end LittThreshold
