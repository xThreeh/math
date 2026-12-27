import ZetaTails.Basic

/-! # The exponent 5

`b n = ⌊(ζ(5) - ∑_{h=1}^{n} 1/h^5)⁻¹⌋`: a formula for every `n ≥ 3` and the recurrence of order seven for `n ≥ 10`. -/

open Finset Filter Topology

namespace ZetaTails

/-- The sum of `1/h^5` over all `h > n`. -/
noncomputable def tail5 (n : ℕ) : ℝ := ∑' i : ℕ, 1 / ((i + n + 1 : ℕ) : ℝ) ^ 5

/-- The sequence: the integer part of the reciprocal of the tail. -/
noncomputable def b (n : ℕ) : ℤ := ⌊(tail5 n)⁻¹⌋

theorem summable_all5 : Summable fun i : ℕ => 1 / ((i : ℝ)) ^ 5 :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

/-- `tail5 n` is the difference `ζ(5) - ∑_{h=1}^{n} 1/h^5`. -/
theorem tail5_eq (n : ℕ) :
    tail5 n = (∑' h : ℕ, 1 / (h : ℝ) ^ 5) - ∑ h ∈ Icc 1 n, 1 / (h : ℝ) ^ 5 := by
  have h := summable_all5.sum_add_tsum_nat_add (n + 1)
  have e : ∑ i ∈ range (n + 1), 1 / (i : ℝ) ^ 5 = ∑ h ∈ Icc 1 n, 1 / (h : ℝ) ^ 5 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, zero_add]
    exact Finset.sum_congr (by ext x; simp only [mem_Ico, mem_Icc]; omega) fun _ _ => rfl
  rw [e] at h
  have : tail5 n = ∑' i : ℕ, 1 / ((i + (n + 1) : ℕ) : ℝ) ^ 5 := rfl
  rw [this]; linarith

theorem tail5_succ (n : ℕ) : tail5 n = 1 / ((n : ℝ) + 1) ^ 5 + tail5 (n + 1) := by
  rw [tail5_eq, tail5_eq, Finset.sum_Icc_succ_top (by omega)]
  push_cast; ring

theorem tail5_tendsto : Tendsto tail5 atTop (𝓝 0) := by
  have h := tendsto_sum_nat_add fun i : ℕ => 1 / (i : ℝ) ^ 5
  have g := h.comp (tendsto_add_atTop_nat 1)
  exact g

/-- The polynomial of the proof. -/
noncomputable def g (x : ℝ) : ℝ := 4 * x ^ 4 + 8 * x ^ 3 + 28 / 3 * x ^ 2 + 16 / 3 * x

theorem inv_tendsto5 (c : ℝ) : Tendsto (fun n : ℕ => 1 / (g n - c)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => g n - c) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ (-c) (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    unfold g; nlinarith [pow_nonneg hn 4, pow_nonneg hn 3, pow_nonneg hn 2]
  simp only [one_div]
  exact h.inv_tendsto_atTop

theorem tail5_upper (n : ℕ) (hn : 1 ≤ n) : tail5 n ≤ 1 / (g n - 1 / 4) := by
  have := nonneg_of_step (fun n => 1 / (g n - 1 / 4) - tail5 n) 1 (fun n hn => ?_)
    (by simpa using (inv_tendsto5 (1 / 4)).sub tail5_tendsto) n hn
  · simpa using this
  · obtain ⟨y, hy, e⟩ : ∃ y : ℝ, 0 ≤ y ∧ (n : ℝ) = y + 1 :=
      ⟨n - 1, by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                 linarith, by ring⟩
    have key : 1 / ((n : ℝ) + 1) ^ 5 ≤ 1 / (g n - 1 / 4) - 1 / (g (n + 1) - 1 / 4) := by
      rw [e]
      have h1 : 0 < g (y + 1) - 1 / 4 := by unfold g; ring_nf; positivity
      have h2 : 0 < g (y + 1 + 1) - 1 / 4 := by unfold g; ring_nf; positivity
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      rw [← sub_nonneg]; unfold g; ring_nf; positivity
    have := tail5_succ n
    push_cast; linarith

/-- One step of the lower bound, with equality at `n = 3`. -/
theorem step5 (n : ℕ) (hn : 3 ≤ n) : 1 / g n - 1 / g (n + 1) ≤ 1 / ((n : ℝ) + 1) ^ 5 := by
  obtain ⟨y, hy, e⟩ : ∃ y : ℝ, 0 ≤ y ∧ (n : ℝ) = y + 3 :=
    ⟨n - 3, by have : (3 : ℝ) ≤ n := by exact_mod_cast hn
               linarith, by ring⟩
  rw [e]
  have h1 : 0 < g (y + 3) := by unfold g; positivity
  have h2 : 0 < g (y + 3 + 1) := by unfold g; positivity
  rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← sub_nonneg]; unfold g; ring_nf; positivity

/-- The same step from `n = 4` on, where it is strict. -/
theorem step5_strict (n : ℕ) (hn : 4 ≤ n) : 1 / g n - 1 / g (n + 1) < 1 / ((n : ℝ) + 1) ^ 5 := by
  obtain ⟨y, hy, e⟩ : ∃ y : ℝ, 0 ≤ y ∧ (n : ℝ) = y + 4 :=
    ⟨n - 4, by have : (4 : ℝ) ≤ n := by exact_mod_cast hn
               linarith, by ring⟩
  rw [e]
  have h1 : 0 < g (y + 4) := by unfold g; positivity
  have h2 : 0 < g (y + 4 + 1) := by unfold g; positivity
  rw [div_sub_div _ _ h1.ne' h2.ne', div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [← sub_pos]; unfold g; ring_nf; positivity

theorem tail5_lower (n : ℕ) (hn : 3 ≤ n) : 1 / g n < tail5 n := by
  have far := nonneg_of_step (fun n => tail5 n - 1 / g n) 3 (fun n hn => ?_)
    (by simpa using tail5_tendsto.sub (inv_tendsto5 0)) (n + 1 + 1) (by omega)
  · have s := step5 n hn
    have s' := step5_strict (n + 1) (by omega)
    have t := tail5_succ n
    have t' := tail5_succ (n + 1)
    push_cast at far s' t'
    linarith
  · have s := step5 n hn
    have := tail5_succ n
    push_cast; linarith

/-- The formula of Xu, with `m = n + 1`, for every `n ≥ 3`. -/
theorem closed_form5 (n : ℕ) (hn : 3 ≤ n) (m : ℤ) (hm : m = n + 1) :
    b n = 4 * m ^ 4 - 8 * m ^ 3 + 9 * m ^ 2 - 5 * m + (m + 1) * (m - 2) / 3 := by
  have low := tail5_lower n hn
  have hx : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < g n := by unfold g; positivity
  have h1 : 0 < g n - 1 / 4 := by unfold g; nlinarith [pow_nonneg (n.cast_nonneg (α := ℝ)) 4, pow_nonneg (n.cast_nonneg (α := ℝ)) 3]
  have pos : 0 < tail5 n := lt_trans (by positivity) low
  have up : (tail5 n)⁻¹ < g n := by
    rw [inv_lt_comm₀ pos h0]; simpa [one_div] using low
  have dn : g n - 1 / 4 ≤ (tail5 n)⁻¹ := by
    rw [le_inv_comm₀ h1 pos]; simpa [one_div] using tail5_upper n (by omega)
  obtain ⟨q, r, hr, e⟩ : ∃ q r : ℕ, r < 3 ∧ n = 3 * q + r := ⟨n / 3, n % 3, by omega, by omega⟩
  have hnR : (n : ℝ) = 3 * q + r := by exact_mod_cast e
  have hnZ : (n : ℤ) = 3 * q + r := by exact_mod_cast e
  rw [hnR] at up dn
  rw [hnZ] at hm
  unfold g at up dn
  have third (z t s : ℤ) (h : z = 3 * t + s) (h0 : 0 ≤ s) (h3 : s < 3) : z / 3 = t := by omega
  interval_cases r
  · rw [third _ (3 * (q : ℤ) ^ 2 + q - 1) 1 (by rw [hm]; push_cast; ring) (by norm_num) (by norm_num), hm, b, Int.floor_eq_iff]
    push_cast at *; constructor <;> linarith
  · rw [third _ (3 * (q : ℤ) ^ 2 + 3 * q) 0 (by rw [hm]; push_cast; ring) (by norm_num) (by norm_num), hm, b, Int.floor_eq_iff]
    push_cast at *; constructor <;> linarith
  · rw [third _ (3 * (q : ℤ) ^ 2 + 5 * q + 1) 1 (by rw [hm]; push_cast; ring) (by norm_num) (by norm_num), hm, b, Int.floor_eq_iff]
    push_cast at *; constructor <;> linarith

/-- The quotient grows by a polynomial when its argument grows by three. -/
theorem quotient (z : ℤ) : (z + 1) * (z - 2) / 3 = (z - 3 + 1) * (z - 3 - 2) / 3 + (2 * z - 4) := by
  have : (z + 1) * (z - 2) = (z - 3 + 1) * (z - 3 - 2) + (2 * z - 4) * 3 := by ring
  rw [this, Int.add_mul_ediv_right _ _ (by norm_num)]

/-- The empirical recurrence of the entry A248234 holds for every `n ≥ 10`. -/
theorem recurrence5 (n : ℕ) (hn : 10 ≤ n) :
    b n = 4 * b (n - 1) - 6 * b (n - 2) + 5 * b (n - 3) - 5 * b (n - 4) + 6 * b (n - 5) - 4 * b (n - 6)
      + b (n - 7) := by
  have c0 := closed_form5 n (by omega) (n + 1) rfl
  have c1 := closed_form5 (n - 1) (by omega) ((n : ℤ) + 1 - 1) (by omega)
  have c2 := closed_form5 (n - 2) (by omega) ((n : ℤ) + 1 - 2) (by omega)
  have c3 := closed_form5 (n - 3) (by omega) ((n : ℤ) + 1 - 3) (by omega)
  have c4 := closed_form5 (n - 4) (by omega) ((n : ℤ) + 1 - 1 - 3) (by omega)
  have c5 := closed_form5 (n - 5) (by omega) ((n : ℤ) + 1 - 2 - 3) (by omega)
  have c6 := closed_form5 (n - 6) (by omega) ((n : ℤ) + 1 - 3 - 3) (by omega)
  have c7 := closed_form5 (n - 7) (by omega) ((n : ℤ) + 1 - 1 - 3 - 3) (by omega)
  have d0 := quotient ((n : ℤ) + 1)
  have d1 := quotient ((n : ℤ) + 1 - 1)
  have d2 := quotient ((n : ℤ) + 1 - 2)
  have d3 := quotient ((n : ℤ) + 1 - 3)
  have d4 := quotient ((n : ℤ) + 1 - 1 - 3)
  rw [d0] at c0
  rw [d1] at c1
  rw [d2] at c2
  rw [d3] at c3
  rw [d4] at c4
  rw [c0, c1, c2, c3, c4, c5, c6, c7, d4, d3]
  ring

/-- The sequence A183861: `c 1 = 1` and `c k = k - 1 + ⌈(k^2 - 1)/3⌉` for `k > 1`. The ceiling of `(k^2 - 1)/3` is the
integer quotient of `k^2 + 1` by `3`. -/
def c (k : ℕ) : ℤ := if k = 1 then 1 else (k : ℤ) - 1 + ((k : ℤ) ^ 2 + 1) / 3

/-- The value at `n = 2`, which the closed form does not cover. -/
theorem b_two : b 2 = 176 := by
  have s := tail5_succ 2
  have low := tail5_lower 3 le_rfl
  have up := tail5_upper 3 (by norm_num)
  norm_num [g] at s low up
  have pos : 0 < tail5 2 := by rw [s]; linarith
  rw [b, Int.floor_eq_iff]
  constructor
  · rw [le_inv_comm₀ (by norm_num) pos]; push_cast; linarith
  · rw [inv_lt_comm₀ pos (by norm_num)]; push_cast; linarith

/-- The conjecture of Ferreira in the entry A248234 holds for every `n ≥ 2`. -/
theorem ferreira5 (n : ℕ) (hn : 2 ≤ n) :
    b n = (2 * n + 1) * ((n : ℤ) ^ 3 + ((n : ℤ) + 1) ^ 3) + c (n - 1) := by
  obtain rfl | h3 : n = 2 ∨ 3 ≤ n := by omega
  · rw [b_two]; norm_num [c]
  rw [closed_form5 n h3 (n + 1) rfl, c, if_neg (by omega), Nat.cast_sub (by omega)]
  have key : ((n : ℤ) + 1 + 1) * ((n : ℤ) + 1 - 2) / 3 = (n : ℤ) - 1 + (((n : ℤ) - 1) ^ 2 + 1) / 3 := by
    obtain ⟨q, r, hr, e⟩ : ∃ q r : ℕ, r < 3 ∧ n = 3 * q + r := ⟨n / 3, n % 3, by omega, by omega⟩
    have hnZ : (n : ℤ) = 3 * q + r := by exact_mod_cast e
    have third (z t s : ℤ) (h : z = 3 * t + s) (h0 : 0 ≤ s) (h3 : s < 3) : z / 3 = t := by omega
    rw [hnZ]
    interval_cases r
    · rw [third _ (3 * (q : ℤ) ^ 2 + q - 1) 1 (by push_cast; ring) (by norm_num) (by norm_num),
        third _ (3 * (q : ℤ) ^ 2 - 2 * q) 2 (by push_cast; ring) (by norm_num) (by norm_num)]
      push_cast; ring
    · rw [third _ (3 * (q : ℤ) ^ 2 + 3 * q) 0 (by push_cast; ring) (by norm_num) (by norm_num),
        third _ (3 * (q : ℤ) ^ 2) 1 (by push_cast; ring) (by norm_num) (by norm_num)]
      push_cast; ring
    · rw [third _ (3 * (q : ℤ) ^ 2 + 5 * q + 1) 1 (by push_cast; ring) (by norm_num) (by norm_num),
        third _ (3 * (q : ℤ) ^ 2 + 2 * q) 2 (by push_cast; ring) (by norm_num) (by norm_num)]
      push_cast; ring
  rw [key]; push_cast; ring

end ZetaTails

#print axioms ZetaTails.tail5_eq
#print axioms ZetaTails.closed_form5
#print axioms ZetaTails.recurrence5
#print axioms ZetaTails.ferreira5
