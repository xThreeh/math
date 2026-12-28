import ZeilbergerUnfairBet.Threshold.Approx
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Combinatorics.Colex
import ZeilbergerUnfairBet.Basic
import ZeilbergerUnfairBet.Threshold.Count

/-!
# Fair bets, and the integers of `Basic`
-/

open Finset LittThreshold ZeilbergerUnfairBet

namespace LittFixed

set_option linter.unusedSectionVars false

variable {q : ℕ} [NeZero q] {l : ℕ}

theorem shift_iff (u v : Fin l → Fin q) {s : ℕ} (hs : 0 < s) (hl : s < l) :
    hasShift u v s = true ↔ Shift l (ext0 u) (ext0 v) s := by
  rw [hasShift_true_iff]
  constructor
  · rintro ⟨_, _, h⟩ i hi
    have := h i (by omega) (by omega)
    simp only [ext0, hi, show i < l by omega, dif_pos]
    rw [← this]; congr 1; ext; simp; omega
  · intro h
    refine ⟨hs, hl, fun i h1 h2 => ?_⟩
    have := h i (by omega)
    simp only [ext0, show i + s < l by omega, h2, dif_pos] at this
    rw [← this]; congr 1; ext; simp; omega

open Classical in
theorem corr_vv (hl : 0 < l) (u v : Fin l → Fin q) : (corr q l u v : ℝ) = (q:ℝ) ^ l * vv l (ext0 u) (ext0 v) := by
  have hq0 : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have key : ∀ n, n < l → (corrAux q l u v n : ℝ) =
      (q:ℝ) ^ l * ∑ s ∈ range (n + 1), if 0 < s ∧ Shift l (ext0 u) (ext0 v) s then ((q:ℝ)⁻¹) ^ s else 0 := by
    intro n
    induction n with
    | zero => intro _; simp [corrAux]
    | succ n ih =>
      intro hn
      rw [corrAux_succ, sum_range_succ, mul_add, ← ih (by omega)]
      push_cast
      congr 1
      have h1 := shift_iff u v (Nat.succ_pos n) hn
      by_cases h : hasShift u v (n + 1) = true
      · rw [if_pos h, if_pos ⟨Nat.succ_pos n, h1.1 h⟩, inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity)]
        push_cast
        rw [← pow_add]; congr 1; omega
      · rw [if_neg h, if_neg fun h2 => h (h1.2 h2.2)]; simp
  rw [corr, key (l - 1) (by omega), vv, show l - 1 + 1 = l by omega]

/-- Words with the same autocorrelation number have the same overlaps. -/
theorem shifts_eq (hq : 2 ≤ q) {A B : ℕ → Fin q} (h : vv l A A = vv l B B) (s : ℕ) (h0 : 0 < s) (hs : s < l) :
    Shift l A A s ↔ Shift l B B s := by
  classical
  have hq0 : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have e : ∀ C : ℕ → Fin q, ((∑ i ∈ (range l).filter (fun i => 0 < l - i ∧ l - i < l ∧ Shift l C C (l - i)), q ^ i : ℕ) : ℝ) =
      (q:ℝ) ^ l * vv l C C := by
    intro C
    rw [vv, mul_sum, sum_filter]
    push_cast
    rw [← sum_subset (s₁ := (range l).filter fun i => 0 < i) (filter_subset _ _), ← sum_subset (s₁ := (range l).filter fun i => 0 < i) (filter_subset _ _)]
    · refine sum_nbij' (fun i => l - i) (fun i => l - i) ?_ ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_filter, mem_range] at hi ⊢; omega
      · intro i hi; simp only [mem_filter, mem_range] at hi ⊢; omega
      · intro i hi; simp only [mem_filter, mem_range] at hi; omega
      · intro i hi; simp only [mem_filter, mem_range] at hi; omega
      · intro i hi
        simp only [mem_filter, mem_range] at hi
        by_cases h3 : Shift l C C (l - i)
        · rw [if_pos ⟨by omega, by omega, h3⟩, if_pos ⟨by omega, h3⟩, inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add]
          congr 1; omega
        · rw [if_neg fun h4 => h3 h4.2.2, if_neg fun h4 => h3 h4.2, mul_zero]
    · intro i hi h3
      simp only [mem_filter, mem_range, not_and, not_lt] at hi h3
      rw [if_neg fun h4 => by have := h3 hi; omega, mul_zero]
    · intro i hi h3
      simp only [mem_filter, mem_range, not_and, not_lt] at hi h3
      rw [if_neg fun h4 => by have := h3 hi; omega]
  have h1 : ∑ i ∈ (range l).filter (fun i => 0 < l - i ∧ l - i < l ∧ Shift l A A (l - i)), q ^ i =
      ∑ i ∈ (range l).filter (fun i => 0 < l - i ∧ l - i < l ∧ Shift l B B (l - i)), q ^ i := by
    have := (e A).trans ((congrArg (fun x => (q:ℝ) ^ l * x) h).trans (e B).symm)
    exact_mod_cast this
  have h2 := Finset.ext_iff.1 (Finset.geomSum_injective hq h1) (l - s)
  simp only [mem_filter, mem_range, show l - (l - s) = s by omega] at h2
  constructor
  · intro h3; exact (h2.1 ⟨by omega, h0, hs, h3⟩).2.2.2
  · intro h3; exact (h2.2 ⟨by omega, h0, hs, h3⟩).2.2.2

/-- A bet with equal autocorrelation numbers is fair for every number of letters. -/
theorem dlt_fair (hq : 2 ≤ q) {A B : ℕ → Fin q} (hAB : ∃ i < l, A i ≠ B i) (h : vv l A A = vv l B B) (n : ℕ) : dlt l A B n = 0 := by
  classical
  have ho : ov l A A = ov l B B := by
    ext s
    simp only [ov, PowerSeries.coeff_mk]
    by_cases h1 : 0 < s ∧ s < l
    · simp only [shifts_eq hq h s h1.1 h1.2]
    · rw [if_neg fun h2 => h1 h2.1, if_neg fun h2 => h1 h2.1]
  have hH : ∀ τ, HS l A B (-τ) = HS l A B τ := fun τ => by simp only [HS, neg_neg, ho]; ring
  have hc : ∀ τ, chi l A B (pt τ) n = chi l A B (pt (-τ)) n := by
    intro τ
    have h1 := HS_mul l A B hAB τ
    have h2 := HS_mul l A B hAB (-τ)
    rw [hH] at h2
    set D := HS l A B τ * (1 - PowerSeries.X) + PowerSeries.C ((q : ℂ)⁻¹ ^ l) * PowerSeries.X ^ l * ES l A B with hD
    have h3 : D * (chiS l A B (pt τ) - chiS l A B (pt (-τ))) = 0 := by rw [hD]; linear_combination h1 - h2
    have hl : l ≠ 0 := by rintro rfl; obtain ⟨i, hi, _⟩ := hAB; omega
    have h4 : D ≠ 0 := by
      intro h5
      have h6 := congrArg PowerSeries.constantCoeff h5
      have o : ∀ u v : ℕ → Fin q, PowerSeries.constantCoeff (ov l u v) = 0 := fun u v => by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [ov]
      simp [hD, HS, o, hl] at h6
      exact h6.elim (hp_ne τ) (hp_ne (-τ))
    have h5 := (mul_eq_zero.1 h3).resolve_left h4
    have h6 := congrArg (PowerSeries.coeff n) (sub_eq_zero.1 h5)
    simpa [chiS] using h6
  obtain ⟨-, e⟩ := dlt_eq l A B n
  have e0 : (fun τ : ℝ => (chi l A B (pt τ) n - chi l A B (pt (-τ)) n) * (wgt τ : ℂ)) = fun _ => 0 := by
    funext τ; rw [← hc τ, sub_self, zero_mul]
  rw [e0, MeasureTheory.integral_zero] at e
  exact (mul_eq_zero.1 e).resolve_left (by simp [Real.pi_ne_zero])

end LittFixed
