import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-! # The integer part of the reciprocal tails of `ζ(4)`

`a n = ⌊(ζ(4) - ∑_{h=1}^{n} 1/h^4)⁻¹⌋`. The formula `closed_form` for every `n ≥ 1`. -/

open Finset Filter Topology

namespace ZetaTails

/-- The sum of `1/h^4` over all `h > n`. -/
noncomputable def tail (n : ℕ) : ℝ := ∑' i : ℕ, 1 / ((i + n + 1 : ℕ) : ℝ) ^ 4

/-- The sequence: the integer part of the reciprocal of the tail. -/
noncomputable def a (n : ℕ) : ℤ := ⌊(tail n)⁻¹⌋

theorem summable_all : Summable fun i : ℕ => 1 / ((i : ℝ)) ^ 4 :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

/-- `tail n` is the difference `ζ(4) - ∑_{h=1}^{n} 1/h^4`. -/
theorem tail_eq (n : ℕ) :
    tail n = (∑' h : ℕ, 1 / (h : ℝ) ^ 4) - ∑ h ∈ Icc 1 n, 1 / (h : ℝ) ^ 4 := by
  have h := summable_all.sum_add_tsum_nat_add (n + 1)
  have e : ∑ i ∈ range (n + 1), 1 / (i : ℝ) ^ 4 = ∑ h ∈ Icc 1 n, 1 / (h : ℝ) ^ 4 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, zero_add]
    exact Finset.sum_congr (by ext x; simp only [mem_Ico, mem_Icc]; omega) fun _ _ => rfl
  rw [e] at h
  have : tail n = ∑' i : ℕ, 1 / ((i + (n + 1) : ℕ) : ℝ) ^ 4 := rfl
  rw [this]; linarith

theorem tail_succ (n : ℕ) : tail n = 1 / ((n : ℝ) + 1) ^ 4 + tail (n + 1) := by
  rw [tail_eq, tail_eq, Finset.sum_Icc_succ_top (by omega)]
  push_cast; ring

theorem tail_tendsto : Tendsto tail atTop (𝓝 0) := by
  have h := tendsto_sum_nat_add fun i : ℕ => 1 / (i : ℝ) ^ 4
  have g := h.comp (tendsto_add_atTop_nat 1)
  exact g

/-- The cubic of the proof. -/
noncomputable def f (x : ℝ) : ℝ := 3 * x ^ 3 + 9 / 2 * x ^ 2 + 15 / 4 * x

theorem inv_tendsto (c : ℝ) (hc : 0 < c) : Tendsto (fun n : ℕ => 1 / (f n + c)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => f n + c) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    unfold f; nlinarith [pow_nonneg hn 3, pow_nonneg hn 2]
  simp only [one_div]
  exact h.inv_tendsto_atTop

/-- A function that goes to zero and never increases from `N` on is not negative there. -/
theorem nonneg_of_step (u : ℕ → ℝ) (N : ℕ) (h : ∀ n ≥ N, u (n + 1) ≤ u n) (l : Tendsto u atTop (𝓝 0)) :
    ∀ n ≥ N, 0 ≤ u n := by
  intro n hn
  refine le_of_tendsto l (eventually_atTop.mpr ⟨n, fun m hm => ?_⟩)
  induction m, hm using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih => exact (h m (by omega)).trans ih

theorem tail_upper (n : ℕ) (hn : 4 ≤ n) : tail n ≤ 1 / (f n + 1) := by
  have := nonneg_of_step (fun n => 1 / (f n + 1) - tail n) 4 (fun n hn => ?_)
    (by simpa using (inv_tendsto 1 one_pos).sub tail_tendsto) n hn
  · simpa using this
  · have hx : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have key : 1 / ((n : ℝ) + 1) ^ 4 ≤ 1 / (f n + 1) - 1 / (f (n + 1) + 1) := by
      have h1 : 0 < f n + 1 := by unfold f; positivity
      have h2 : 0 < f (n + 1) + 1 := by unfold f; positivity
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      obtain ⟨y, hy, e⟩ : ∃ y : ℝ, 0 ≤ y ∧ (n : ℝ) = y + 4 := ⟨n - 4, by linarith, by ring⟩
      rw [e, ← sub_nonneg]; unfold f; ring_nf; positivity
    have := tail_succ n
    push_cast; linarith

theorem tail_lower (n : ℕ) : 1 / (f n + 9 / 8) ≤ tail n := by
  have := nonneg_of_step (fun n => tail n - 1 / (f n + 9 / 8)) 0 (fun n _ => ?_)
    (by simpa using tail_tendsto.sub (inv_tendsto (9 / 8) (by norm_num))) n (Nat.zero_le _)
  · simpa using this
  · have key : 1 / (f n + 9 / 8) - 1 / (f (n + 1) + 9 / 8) ≤ 1 / ((n : ℝ) + 1) ^ 4 := by
      have h1 : 0 < f n + 9 / 8 := by unfold f; positivity
      have h2 : 0 < f (n + 1) + 9 / 8 := by unfold f; positivity
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      rw [← sub_nonneg]; unfold f; ring_nf; positivity
    have := tail_succ n
    push_cast; linarith

/-- The formula of the entry, for every `n ≥ 1`. -/
theorem closed_form (n : ℕ) (hn : 1 ≤ n) :
    a n = 3 * n ^ 3 + (9 * n ^ 2 + 7 * n) / 2 + 1 + n / 4 := by
  have low := tail_lower n
  have h9 : 0 < f n + 9 / 8 := by unfold f; positivity
  have pos : 0 < tail n := lt_of_lt_of_le (by positivity) low
  have up : (tail n)⁻¹ ≤ f n + 9 / 8 := by
    rw [inv_le_comm₀ pos h9]; simpa [one_div] using low
  obtain ⟨q, r, hr, e⟩ : ∃ q r : ℕ, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
  obtain ⟨p, hp⟩ : ∃ p : ℤ, 9 * (n : ℤ) ^ 2 + 7 * n = 2 * p := by
    have : (2 : ℤ) ∣ 9 * (n : ℤ) ^ 2 + 7 * n := by
      rcases Int.even_or_odd' (n : ℤ) with ⟨m, h | h⟩ <;> rw [h]
      · exact ⟨18 * m ^ 2 + 7 * m, by ring⟩
      · exact ⟨18 * m ^ 2 + 25 * m + 8, by ring⟩
    exact this
  have hq : (n : ℤ) / 4 = q := by omega
  rw [hq, hp, Int.mul_ediv_cancel_left _ two_ne_zero, a, Int.floor_eq_iff]
  have hpR : 9 * (n : ℝ) ^ 2 + 7 * n = 2 * p := by exact_mod_cast hp
  have hnR : (n : ℝ) = 4 * q + r := by exact_mod_cast e
  have hrR : (r : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hr
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  constructor
  · by_cases h4 : 4 ≤ n
    · have h1 : 0 < f n + 1 := by unfold f; positivity
      have : f n + 1 ≤ (tail n)⁻¹ := by
        rw [le_inv_comm₀ h1 pos]; simpa [one_div] using tail_upper n h4
      unfold f at this; linarith
    · have t4 := tail_upper 4 le_rfl
      have t3 := tail_succ 3
      have t2 := tail_succ 2
      have t1 := tail_succ 1
      norm_num [f] at t4 t3 t2 t1
      have hx : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hx with rfl | rfl | rfl <;>
      · obtain rfl : q = 0 := by omega
        norm_num at hpR ⊢
        rw [le_inv_comm₀ (by linarith) pos]
        first
          | (have : (p : ℝ) = 8 := by linarith
             rw [this]; norm_num; linarith)
          | (have : (p : ℝ) = 25 := by linarith
             rw [this]; norm_num; linarith)
          | (have : (p : ℝ) = 51 := by linarith
             rw [this]; norm_num; linarith)
  · unfold f at up; linarith

end ZetaTails
