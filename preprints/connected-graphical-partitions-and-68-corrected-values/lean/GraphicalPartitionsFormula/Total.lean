import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import GraphicalPartitionsFormula.Growth

/-! # The induction -/

open Finset Real

namespace GraphicalPartitionsFormula

theorem basel_tail (Q : ℕ) (hQ : 1 ≤ Q) :
    π ^ 2 / 6 - 1 / Q ≤ ∑ k ∈ range Q, 1 / ((k : ℝ) + 1) ^ 2 := by
  have hmono : ∀ j, ∑ k ∈ range (Q + j), 1 / ((k : ℝ) + 1) ^ 2 + 1 / ((Q + j : ℕ) : ℝ)
      ≤ ∑ k ∈ range Q, 1 / ((k : ℝ) + 1) ^ 2 + (1 : ℝ) / (Q : ℝ) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      refine le_trans ?_ ih
      rw [← Nat.add_assoc, sum_range_succ, add_assoc]
      refine add_le_add_right ?_ _
      have h0 : (0 : ℝ) < ((Q + j : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q + j by omega)
      set m : ℝ := ((Q + j : ℕ) : ℝ)
      rw [Nat.cast_add, Nat.cast_one, div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) h0]
      nlinarith [sq_nonneg m]
  have hz := hasSum_zeta_two
  have hb : ∀ n, ∑ k ∈ range n, 1 / (k : ℝ) ^ 2 ≤ ∑ k ∈ range Q, 1 / ((k : ℝ) + 1) ^ 2 + (1 : ℝ) / (Q : ℝ) := by
    intro n
    have h1 : ∑ k ∈ range n, 1 / (k : ℝ) ^ 2 ≤ ∑ k ∈ range (Q + n + 1), 1 / (k : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => by positivity
    rw [sum_range_succ'] at h1
    have h2 := hmono n
    have h3 : (0 : ℝ) ≤ 1 / ((Q + n : ℕ) : ℝ) := by positivity
    have h4 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
    rw [h4, add_zero] at h1
    simp only [Nat.cast_add, Nat.cast_one] at h1 h2 h3
    linarith
  have := hz.tsum_eq ▸ Real.tsum_le_of_sum_range_le (fun k => by positivity) hb
  linarith

theorem basel_le (Q : ℕ) : ∑ k ∈ range Q, 1 / ((k : ℝ) + 1) ^ 2 ≤ π ^ 2 / 6 := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have := sum_le_hasSum (range Q) (fun k _ => by positivity) h
  simpa using this

theorem exp_sum_le {α : ℝ} (hα : 0 < α) (Q : ℕ) :
    ∑ k ∈ range Q, exp (-(α * (k + 1 : ℕ))) ≤ 1 / α := by
  have y0 := exp_pos (-α)
  have y1 := exp_neg_lt_one hα
  have e : ∀ k ∈ range Q, exp (-(α * (k + 1 : ℕ))) = exp (-α) * exp (-α) ^ k := by
    intro k _
    rw [← pow_succ', ← exp_nat_mul]; congr 1; push_cast; ring
  rw [sum_congr rfl e, ← mul_sum]
  have g : ∑ k ∈ range Q, exp (-α) ^ k ≤ 1 / (1 - exp (-α)) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    linarith [pow_nonneg y0.le Q]
  refine (mul_le_mul_of_nonneg_left g y0.le).trans ?_
  rw [mul_one_div, div_le_div_iff₀ (by linarith) hα]
  have h3 := mul_le_mul_of_nonneg_left (add_one_le_exp α) y0.le
  rw [← exp_add, neg_add_cancel, exp_zero] at h3
  linarith

/-- The bound of one column, with `P = α² N` and `s = 1 / (k + 1)²`. -/
theorem column' {N k : ℕ} (hN : 2 ≤ N) (hx : sad N * (k + 1 : ℕ) ≤ 3) (hs : 40 ≤ sad N * N)
    (hP : 3 / 2 ≤ sad N ^ 2 * N) :
    (1 / sad N ^ 2 + 2 / (sad N ^ 2 * N * sad N) - 160000) * (1 / ((k : ℝ) + 1) ^ 2)
      - 1 / 12 - (1 / 50 + 200 * (1 / ((k : ℝ) + 1) ^ 2)) - 1 / (4 * (sad N * N))
      - exp (-(sad N * (k + 1 : ℕ))) - 7 / 4 * (3 / (sad N * N)) ≤ ∑ v ∈ rng N (k + 1), term N (k + 1) v := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hα := sad_pos (show 1 ≤ N by omega)
  refine le_trans ?_ (column hN (show 1 ≤ k + 1 by omega) hx hs)
  set α := sad N
  set m : ℝ := ((k + 1 : ℕ) : ℝ) with hm
  have em : (k : ℝ) + 1 = m := by rw [hm]; push_cast; ring
  rw [em]
  have hm0 : 0 < m := by rw [← em]; positivity
  have hm1 : 1 ≤ m := by rw [← em]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hP0 : 0 < α ^ 2 * N := by positivity
  have r1 : 21 / 4 / (α ^ 2 * N) * (1 / m) ≤ 1 / 50 + 200 * (1 / m ^ 2) := by
    have a : 21 / 4 / (α ^ 2 * N) ≤ 7 / 2 := by rw [div_le_iff₀ hP0]; linarith
    have b : 0 < 1 / m := by positivity
    have c : 1 / m ^ 2 = (1 / m) ^ 2 := by rw [one_div_pow]
    rw [c]
    nlinarith [sq_nonneg (1 / m - 1 / 100), mul_le_mul_of_nonneg_right a b.le]
  have r2 : 157464 / (α ^ 2 * N) ^ 2 * (1 / m ^ 2) ≤ 160000 * (1 / m ^ 2) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have r3 : 7 / 4 * m / N ≤ 7 / 4 * (3 / (α * N)) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ hN0 (by positivity)]
    nlinarith
  have e : (1 / (α * m) ^ 2 - 1 / 12) + 7 / 4 * m / N * (2 / (α * m) ^ 3 - 3 / (α * m) ^ 2)
      - α * m ^ 2 / (4 * N) * (6 / (α * m) ^ 4 + 1 / (α * m) ^ 2)
      - α * m ^ 3 / N ^ 2 * (24 * (6561 / (α * m) ^ 5)) - exp (-(α * m)) - 7 / 4 * m / N
      = (1 / α ^ 2 + 2 / (α ^ 2 * N * α)) * (1 / m ^ 2) - 1 / 12 - 21 / 4 / (α ^ 2 * N) * (1 / m)
        - 1 / (4 * (α * N)) - 157464 / (α ^ 2 * N) ^ 2 * (1 / m ^ 2) - exp (-(α * m)) - 7 / 4 * m / N := by
    field_simp
    ring
  rw [e]
  linarith

/-- The sum over `k` is at least `N`, for every large `N`. -/
theorem total {N : ℕ} (hN : 2 * 10 ^ 14 ≤ N) :
    ∃ Q : ℕ, (N : ℝ) ≤ ∑ k ∈ range Q, ∑ v ∈ rng N (k + 1), term N (k + 1) v := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN4 : (2 * 10 ^ 14 : ℝ) ≤ N := by exact_mod_cast hN
  have hα := sad_pos hN1
  have hsq := sad_sq hN1
  have hp1 := pi_gt_three
  have hp2 := pi_lt_d2
  have q1 : 3 / 2 ≤ sad N ^ 2 * N := by rw [hsq]; nlinarith
  have q2 : sad N ^ 2 * N ≤ 5 / 3 := by rw [hsq]; nlinarith
  have hsmall : sad N ≤ 1 / 10 ^ 7 := by
    by_contra hc
    have : (1 / 10 ^ 7 : ℝ) ^ 2 < sad N ^ 2 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    nlinarith
  have hbig : 1000 ≤ sad N * N := by nlinarith
  set Q := ⌊3 / sad N⌋₊ with hQdef
  have hQ1 : (Q : ℝ) ≤ 3 / sad N := Nat.floor_le (by positivity)
  have hQ2 : 5 / 2 / sad N ≤ Q := by
    have h := Nat.lt_floor_add_one (3 / sad N)
    have h2 : 1 ≤ 1 / 2 / sad N := by rw [le_div_iff₀ hα]; linarith
    have h3 : 3 / sad N = 5 / 2 / sad N + 1 / 2 / sad N := by ring
    rw [← hQdef] at h
    linarith
  have hQpos : 1 ≤ Q := by
    have h2 : (1 : ℝ) ≤ 5 / 2 / sad N := by rw [le_div_iff₀ hα]; linarith
    exact_mod_cast h2.trans hQ2
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hQα : Q * sad N ≤ 3 := (le_div_iff₀ hα).1 hQ1
  refine ⟨Q, ?_⟩
  refine le_trans ?_ (sum_le_sum fun k hk => column' (k := k) (by omega) ?_ (by linarith) q1)
  swap
  · have : ((k + 1 : ℕ) : ℝ) ≤ Q := by exact_mod_cast mem_range.1 hk
    nlinarith
  have hexp := exp_sum_le hα Q
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hb := basel_tail Q hQpos
  have hb2 := basel_le Q
  set S := ∑ k ∈ range Q, 1 / ((k : ℝ) + 1) ^ 2
  set α := sad N
  rw [← hsq] at hb hb2
  set P := α ^ 2 * N with hP
  have hS0 : S ≤ 5 / 3 := hb2.trans q2
  set u := 1 / α with hu
  have hu0 : 10 ^ 7 ≤ u := by
    rw [hu, le_div_iff₀ hα]
    calc (10 : ℝ) ^ 7 * α ≤ 10 ^ 7 * (1 / 10 ^ 7) := by gcongr
      _ = 1 := by norm_num
  have hQu : (Q : ℝ) ≤ 3 * u := by rw [hu]; linarith [show 3 * (1 / α) = 3 / α by ring]
  have hiQ : 1 / (Q : ℝ) ≤ 2 / 5 * α := by
    rw [div_le_iff₀ hQ0]
    have := (div_le_iff₀ hα).1 hQ2
    linarith
  have huα : u * α = 1 := by rw [hu]; field_simp
  -- the main term
  have m1 : (N : ℝ) - 2 / 5 * u ≤ 1 / α ^ 2 * S := by
    have h1 : P - 2 / 5 * α ≤ S := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / α ^ 2 by positivity)
    refine le_trans (le_of_eq ?_) h2
    rw [hP, hu]; field_simp
  have m2 : 2 * u - 1 ≤ 2 / (P * α) * S := by
    have hP0 : 0 < P := by positivity
    have h1 : P - 2 / 5 * α ≤ S := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / (P * α) by positivity)
    refine le_trans ?_ h2
    have e : 2 / (P * α) * (P - 2 / 5 * α) = 2 * u - 4 / 5 / P := by rw [hu]; field_simp; ring
    rw [e]
    have : 4 / 5 / P ≤ 1 := by rw [div_le_iff₀ hP0]; linarith
    linarith
  have m3 : (Q : ℝ) * (1 / (4 * (α * N))) ≤ 1 := by
    have h1 : α * N = P * u := by rw [hP, hu]; field_simp
    rw [h1, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have m4 : (Q : ℝ) * (7 / 4 * (3 / (α * N))) ≤ 12 := by
    have h1 : α * N = P * u := by rw [hP, hu]; field_simp
    have h2 : (Q : ℝ) * (7 / 4 * (3 / (P * u))) = (21 / 4 * Q) / (P * u) := by ring
    rw [h1, h2, div_le_iff₀ (by positivity)]
    nlinarith
  have e : (1 / α ^ 2 + 2 / (P * α) - 160000) * S = 1 / α ^ 2 * S + 2 / (P * α) * S - 160000 * S := by ring
  rw [e]
  linarith

/-- The induction. -/
theorem growth (a : ℕ → ℝ) (h1 : ∀ N, 2 ≤ N → 1 ≤ a N)
    (hrec : ∀ N Q : ℕ, ∑ k ∈ range Q, ∑ v ∈ rng N (k + 1),
      ((v : ℝ) + 2) * a (N - (k + 1) * (v + 2)) ≤ N * a N) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → c * f N ≤ a N := by
  have hE0 : 0 < E (2 * 10 ^ 14) := exp_pos _
  refine ⟨1 / E (2 * 10 ^ 14), by positivity, fun N => ?_⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rcases le_total N (2 * 10 ^ 14) with h | h
    · refine le_trans ?_ (h1 N hN)
      rw [one_div_mul_eq_div, div_le_one hE0]
      have hmon : E N ≤ E (2 * 10 ^ 14) := by
        unfold E
        have : (N : ℝ) ≤ ((2 * 10 ^ 14 : ℕ) : ℝ) := by exact_mod_cast h
        gcongr
      refine le_trans ?_ hmon
      refine div_le_self (exp_pos _).le (one_le_rpow ?_ (by norm_num))
      exact_mod_cast (show 1 ≤ N by omega)
    · obtain ⟨Q, hQ⟩ := total h
      have hf := f_pos (show 1 ≤ N by omega)
      have hc : 0 < 1 / E (2 * 10 ^ 14) * f N := by positivity
      have h2 := mul_le_mul_of_nonneg_left hQ hc.le
      have h3 : 1 / E (2 * 10 ^ 14) * f N * ∑ k ∈ range Q, ∑ v ∈ rng N (k + 1), term N (k + 1) v ≤ N * a N := by
        refine le_trans ?_ (hrec N Q)
        rw [mul_sum]
        refine sum_le_sum fun k _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun v hv => ?_
        have hlt := (mem_filter.1 hv).2
        have hpos : 0 < (k + 1) * (v + 2) := by positivity
        have h4 := ih (N - (k + 1) * (v + 2)) (by omega) (by omega)
        have h5 := mul_le_mul_of_nonneg_left (f_ratio (show (k + 1) * (v + 2) < N by omega))
          (show 0 ≤ 1 / E (2 * 10 ^ 14) by positivity)
        have h6 := mul_le_mul_of_nonneg_left (h5.trans h4) (show (0 : ℝ) ≤ (v : ℝ) + 2 by positivity)
        refine le_trans (le_of_eq ?_) h6
        unfold term; ring
      have h7 := h2.trans h3
      rw [mul_comm] at h7
      exact le_of_mul_le_mul_left h7 hN0

end GraphicalPartitionsFormula
