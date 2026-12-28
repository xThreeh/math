import ZeilbergerUnfairBet.Threshold.Const
import ZeilbergerUnfairBet.Basic

/-!
# Fair bets, the change of order and the bound of the variance
-/

open Finset PowerSeries

namespace LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q}

omit [NeZero q] in
theorem score_swap (l : ℕ) (A B : ℕ → Fin q) (n : ℕ) (x : ℕ → Fin q) : score l B A n x = -score l A B n x := by
  induction n with
  | zero => simp [score]
  | succ n ih => simp only [score, ih]; ring

theorem dlt_swap (l : ℕ) (A B : ℕ → Fin q) (n : ℕ) : dlt l B A n = -dlt l A B n := by
  have : (fun x => (Int.sign (score l B A n x) : ℂ)) = fun x => (-1) * (Int.sign (score l A B n x) : ℂ) := by
    ext x; rw [score_swap, Int.sign_neg]; push_cast; ring
  rw [dlt, this, av_mul, dlt]; ring

theorem digits_lt {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 2) (l : ℕ) (e : ℕ → ℝ) (he : ∀ s, |e s| ≤ 1) : |∑ s ∈ range l, e s * y ^ s| < 2 := by
  induction l generalizing e with
  | zero => simp
  | succ l ih =>
    have h2 : ∑ s ∈ range (l + 1), e s * y ^ s = e 0 + y * ∑ s ∈ range l, e (s + 1) * y ^ s := by
      rw [sum_range_succ', mul_sum, add_comm]; congr 1
      · simp
      · exact sum_congr rfl fun s _ => by ring
    have h3 := ih (fun s => e (s + 1)) fun s => he _
    rw [h2]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_of_pos h0]
    have := he 0
    nlinarith [abs_nonneg (∑ s ∈ range l, e (s + 1) * y ^ s)]

/-- The digits of a number are unique. -/
theorem digits_zero {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 2) (l : ℕ) (e : ℕ → ℝ) (he : ∀ s, e s = 0 ∨ |e s| = 1)
    (h : ∑ s ∈ range l, e s * y ^ s = 0) : ∀ s < l, e s = 0 := by
  induction l generalizing e with
  | zero => intro s hs; omega
  | succ l ih =>
    have h2 : ∑ s ∈ range (l + 1), e s * y ^ s = e 0 + y * ∑ s ∈ range l, e (s + 1) * y ^ s := by
      rw [sum_range_succ', mul_sum, add_comm]; congr 1
      · simp
      · exact sum_congr rfl fun s _ => by ring
    have hb : ∀ s, |e s| ≤ 1 := fun s => by rcases he s with h | h <;> simp [h]
    have h3 := digits_lt h0 h1 l (fun s => e (s + 1)) fun s => hb _
    rw [h2] at h
    have h4 : e 0 = 0 := by
      rcases he 0 with h5 | h5
      · exact h5
      · exfalso
        have h6 : e 0 = -(y * ∑ s ∈ range l, e (s + 1) * y ^ s) := by linarith
        rw [h6, abs_neg, abs_mul, abs_of_pos h0] at h5
        nlinarith [abs_nonneg (∑ s ∈ range l, e (s + 1) * y ^ s)]
    have h5 : ∑ s ∈ range l, e (s + 1) * y ^ s = 0 := by
      rw [h4, zero_add] at h
      exact (mul_eq_zero.1 h).resolve_left h0.ne'
    intro s hs
    cases s with
    | zero => exact h4
    | succ s => exact ih (fun s => e (s + 1)) (fun s => he _) h5 s (by omega)

omit [NeZero q] in
theorem shifts_eq (hq : 2 ≤ q) (h : gW l A B = 0) : ∀ s, 0 < s → s < l → (Shift l A A s ↔ Shift l B B s) := by
  classical
  obtain ⟨h0, h1⟩ := inv_bounds hq
  have h2 := digits_zero h0 h1 l (fun s => (if 0 < s ∧ Shift l B B s then 1 else 0) - (if 0 < s ∧ Shift l A A s then 1 else 0))
    (fun s => by split_ifs <;> simp) (by
      refine Eq.trans ?_ h
      rw [gW, vv, vv, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> simp)
  intro s hs hsl
  have := h2 s hsl
  by_cases a : Shift l A A s <;> by_cases b : Shift l B B s <;> simp [a, b, hs] at this ⊢

/-- With `g = 0` the bet is exactly fair. -/
theorem dlt_tie (hq : 2 ≤ q) (hl : Large q l) (hAB : ∃ i < l, A i ≠ B i) (h : gW l A B = 0) (n : ℕ) : dlt l A B n = 0 := by
  classical
  have ho : ov l A A = ov l B B := by
    ext s
    simp only [ov, coeff_mk]
    by_cases hs : 0 < s ∧ s < l
    · simp [hs, shifts_eq hq h s hs.1 hs.2]
    · simp [hs]
  have hH : ∀ τ : ℝ, HS l A B τ = HS l A B (-τ) := by
    intro τ; simp only [HS, ho, neg_neg]; ring
  have hc : ∀ τ : ℝ, chiS l A B (pt τ) = chiS l A B (pt (-τ)) := by
    intro τ
    have e1 := HS_mul (hAB := hAB) (τ := τ)
    have e2 := HS_mul (hAB := hAB) (τ := -τ)
    rw [← hH τ] at e2
    obtain ⟨J, hJ, -, -⟩ := HS_inv hq hl.1 hAB τ
    set H := HS l A B τ
    set K := C ((q : ℂ)⁻¹ ^ l) * X ^ l * ES l A B
    have f1 : (chiS l A B (pt τ) - chiS l A B (pt (-τ))) * (H * (1 - X) + K) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.1 f1 with f2 | f2
    · exact sub_eq_zero.1 f2
    · exfalso
      have f3 : H = 0 := by linear_combination (chiS l A B (pt τ)) * f2 - e1
      rw [f3, mul_zero] at hJ
      exact zero_ne_one hJ
  have hchi : ∀ τ : ℝ, chi l A B (pt τ) n = chi l A B (pt (-τ)) n := fun τ => by
    have := congrArg (coeff n) (hc τ)
    simpa [chiS, coeff_mk] using this
  have h1 := (dlt_eq l A B n).2
  simp only [fun τ => sub_eq_zero.2 (hchi τ), zero_mul, MeasureTheory.integral_zero] at h1
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact (mul_eq_zero.1 h1).resolve_left hpi

omit [NeZero q] in
theorem hasShift_iff {s : ℕ} (u v : ℕ → Fin q) (h1 : 1 ≤ s) (h2 : s < l) :
    ZeilbergerUnfairBet.hasShift (fun i : Fin l => u i) (fun i : Fin l => v i) s = true ↔ Shift l u v s := by
  rw [ZeilbergerUnfairBet.hasShift, if_pos (by simp [h1, h2]), ZeilbergerUnfairBet.hasShiftAux_true_iff]
  constructor
  · intro h i hi
    have := h i (by omega) (by omega) (by omega)
    simpa [add_comm] using this
  · intro h i hi _ _
    have := h i (by omega)
    simpa [add_comm] using this

theorem corr_eq (hl : 1 ≤ l) (u v : ℕ → Fin q) :
    (ZeilbergerUnfairBet.corr q l (fun i : Fin l => u i) (fun i : Fin l => v i) : ℝ) = (q:ℝ) ^ l * vv l u v := by
  classical
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have key : ∀ k, k < l → (ZeilbergerUnfairBet.corrAux q l (fun i : Fin l => u i) (fun i : Fin l => v i) k : ℝ) =
      (q:ℝ) ^ l * ∑ s ∈ range (k + 1), if 0 < s ∧ Shift l u v s then ((q:ℝ)⁻¹) ^ s else 0 := by
    intro k
    induction k with
    | zero => intro _; simp [ZeilbergerUnfairBet.corrAux]
    | succ k ih =>
      intro hk
      rw [ZeilbergerUnfairBet.corrAux, sum_range_succ, mul_add, ← ih (by omega), Nat.cast_add]
      congr 1
      by_cases h : Shift l u v (k + 1)
      · rw [if_pos ((hasShift_iff u v (by omega) hk).2 h), if_pos ⟨by omega, h⟩, inv_pow, Nat.cast_pow,
          pow_sub₀ _ hq (by omega)]
      · rw [if_neg (fun h' => h ((hasShift_iff u v (by omega) hk).1 h')), if_neg (fun h' => h h'.2)]; simp
  rw [ZeilbergerUnfairBet.corr, key _ (by omega), Nat.sub_add_cancel hl, vv]

/-- The lower bound for the variance. -/
theorem quarter (hq : 2 ≤ q) (hl : 3 ≤ l) (hB : ¬ Shift l B B 1) (hg : 0 < gW l A B) : 1 / 4 ≤ eW l A B := by
  have hqr : (0:ℝ) < (q:ℝ) ^ l := by have := Nat.pos_of_ne_zero (NeZero.ne q); positivity
  have h := ZeilbergerUnfairBet.denom_ge_quarter_nonconst hq hl (fun i : Fin l => A i) (fun i : Fin l => B i)
    (fun hc => hB fun i hi => hc ⟨i + 1, hi⟩ ⟨i, by omega⟩) (by
      have : (ZeilbergerUnfairBet.corr q l (fun i : Fin l => A i) (fun i : Fin l => A i) : ℝ) <
          ZeilbergerUnfairBet.corr q l (fun i : Fin l => B i) (fun i : Fin l => B i) := by
        rw [corr_eq (by omega), corr_eq (by omega)]
        exact mul_lt_mul_of_pos_left (by unfold gW at hg; linarith) hqr
      exact_mod_cast this)
  have h2 : ((q:ℝ) ^ l) ≤ 4 * ((q:ℝ) ^ l * eW l A B) := by
    have h3 : (((q:ℤ) ^ l : ℤ) : ℝ) ≤ ((4 * ZeilbergerUnfairBet.denomInt q l (fun i : Fin l => A i) (fun i : Fin l => B i) : ℤ) : ℝ) := by
      exact_mod_cast h
    rw [ZeilbergerUnfairBet.denomInt] at h3
    push_cast at h3
    rw [corr_eq (by omega), corr_eq (by omega), corr_eq (by omega), corr_eq (by omega)] at h3
    unfold eW; linarith
  nlinarith

end LittThreshold
