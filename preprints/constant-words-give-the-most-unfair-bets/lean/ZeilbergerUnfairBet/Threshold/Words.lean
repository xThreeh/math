import ZeilbergerUnfairBet.Threshold.Overlaps
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Random words and the exact recurrences for the score

A word is a sequence `x : ℕ → Fin q` of which only the first `n` letters are read. `av n f` is the mean of `f` over the
`q ^ n` words of length `n`.
-/

open Finset Function

set_option linter.unusedSectionVars false

namespace LittThreshold

variable {q : ℕ} [NeZero q]

/-- The mean over the first `n` letters. -/
noncomputable def av : ℕ → ((ℕ → Fin q) → ℂ) → ℂ
  | 0, f => f fun _ => 0
  | n + 1, f => av n fun x => (q : ℂ)⁻¹ * ∑ a, f (update x n a)

/-- `f` depends only on the first `n` letters. -/
def Dep {β : Type*} (n : ℕ) (f : (ℕ → Fin q) → β) : Prop := ∀ x y, (∀ i < n, x i = y i) → f x = f y

theorem Dep.mono {β : Type*} {n m : ℕ} (h : n ≤ m) {f : (ℕ → Fin q) → β} (hf : Dep n f) : Dep m f :=
  fun x y hxy => hf x y fun i hi => hxy i (hi.trans_le h)

theorem Dep.update {β : Type*} {n : ℕ} {f : (ℕ → Fin q) → β} (hf : Dep n f) (x : ℕ → Fin q) (a : Fin q) :
    f (update x n a) = f x :=
  hf _ _ fun i hi => by simp [Function.update_of_ne hi.ne]

theorem q_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)

theorem av_add (n : ℕ) (f g : (ℕ → Fin q) → ℂ) : av n (fun x => f x + g x) = av n f + av n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [av, ← ih, sum_add_distrib, mul_add]

theorem av_mul (n : ℕ) (c : ℂ) (f : (ℕ → Fin q) → ℂ) : av n (fun x => c * f x) = c * av n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [av, ← ih, mul_sum]
    congr 1; ext x; refine sum_congr rfl fun a _ => by ring

theorem av_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → (ℕ → Fin q) → ℂ) :
    av n (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, av n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using av_mul n 0 (fun _ : ℕ → Fin q => 0)
  | insert i s hi ih => simp only [sum_insert hi, av_add, ih]

theorem av_succ_of_dep {n : ℕ} {f : (ℕ → Fin q) → ℂ} (hf : Dep n f) : av (n + 1) f = av n f := by
  simp only [av]
  congr 1; ext x
  simp only [hf.update, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ q_ne, one_mul]

theorem av_of_dep {n m : ℕ} (h : n ≤ m) {f : (ℕ → Fin q) → ℂ} (hf : Dep n f) : av m f = av n f := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih => rw [av_succ_of_dep (hf.mono h), ih]

/-- The letters in the places from `m` to `m + s - 1` are independent from the first `m` letters. -/
theorem av_block (m s : ℕ) {f : (ℕ → Fin q) → ℂ} (hf : Dep m f) (c : ℕ → Fin q) :
    av (m + s) (fun x => if ∀ i < s, x (m + i) = c i then f x else 0) = ((q : ℂ)⁻¹) ^ s * av m f := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, av, pow_succ', mul_assoc, ← ih, ← av_mul]
    congr 1; ext x
    congr 1
    rw [Finset.sum_eq_single (c s)]
    · have h1 : f (update x (m + s) (c s)) = f x := (hf.mono (Nat.le_add_right m s)).update x _
      have h2 : (∀ i < s + 1, update x (m + s) (c s) (m + i) = c i) ↔ ∀ i < s, x (m + i) = c i := by
        constructor
        · intro h i hi
          have := h i (by omega)
          rwa [Function.update_of_ne (by omega)] at this
        · intro h i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
          · rw [Function.update_of_ne (by omega)]; exact h i h3
          · simp
      simp only [h1, h2]
    · intro a _ ha
      rw [if_neg]
      intro h
      have := h s (by omega)
      simp at this
      exact ha this
    · simp

/-- The word `A` of length `l` ends after the first `n` letters of `x`. -/
def Ends (l : ℕ) (A x : ℕ → Fin q) (n : ℕ) : Prop := l ≤ n ∧ ∀ i < l, x (n - l + i) = A i

open Classical in
/-- The number of times that `A` occurs in the first `n` letters less the number of times that `B` does. -/
noncomputable def score (l : ℕ) (A B : ℕ → Fin q) : ℕ → (ℕ → Fin q) → ℤ
  | 0, _ => 0
  | n + 1, x => score l A B n x + (if Ends l A x (n + 1) then 1 else 0) - (if Ends l B x (n + 1) then 1 else 0)

theorem ends_dep (l : ℕ) (A : ℕ → Fin q) (n : ℕ) : Dep n fun x => Ends l A x n := by
  intro x y h
  simp only [Ends, eq_iff_iff]
  refine and_congr_right fun hl => forall₂_congr fun i hi => ?_
  rw [h _ (by omega)]

open Classical in
theorem score_dep (l : ℕ) (A B : ℕ → Fin q) (n : ℕ) : Dep n (score l A B n) := by
  induction n with
  | zero => intro x y _; rfl
  | succ n ih =>
    intro x y h
    have h1 := ends_dep l A (n + 1) x y h
    have h2 := ends_dep l B (n + 1) x y h
    simp only [eq_iff_iff] at h1 h2
    simp only [score]
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl, ih x y fun i hi => h i (by omega)]

section
variable (l : ℕ) (A B : ℕ → Fin q) (t : ℂ)

/-- The characteristic function of the score. -/
noncomputable def chi (n : ℕ) : ℂ := av n fun x => t ^ score l A B n x

open Classical in
/-- The part of `chi` with an occurrence of `C` at the end. -/
noncomputable def chiEnd (C : ℕ → Fin q) (n : ℕ) : ℂ := av n fun x => if Ends l C x n then t ^ score l A B n x else 0

open Classical in
theorem step (ht : t ≠ 0) (hAB : ∃ i < l, A i ≠ B i) (n : ℕ) (x : ℕ → Fin q) :
    t ^ score l A B (n + 1) x = t ^ score l A B n x +
      ((1 - t⁻¹) * (if Ends l A x (n + 1) then t ^ score l A B (n + 1) x else 0) +
        (1 - t) * (if Ends l B x (n + 1) then t ^ score l A B (n + 1) x else 0)) := by
  obtain ⟨i, hi, hne⟩ := hAB
  by_cases h1 : Ends l A x (n + 1) <;> by_cases h2 : Ends l B x (n + 1)
  · exact absurd ((h1.2 i hi).symm.trans (h2.2 i hi)) hne
  · simp only [score, h1, h2, if_true, if_false, sub_zero, zpow_add₀ ht, zpow_one]
    field_simp; ring
  · simp only [score, h1, h2, if_true, if_false, add_zero, zpow_sub₀ ht, zpow_one]
    field_simp; ring
  · simp [score, h1, h2]

theorem chi_zero : chi l A B t 0 = 1 := by simp [chi, av, score]

theorem chi_succ (ht : t ≠ 0) (hAB : ∃ i < l, A i ≠ B i) (n : ℕ) :
    chi l A B t (n + 1) = chi l A B t n + ((1 - t⁻¹) * chiEnd l A B t A (n + 1) + (1 - t) * chiEnd l A B t B (n + 1)) := by
  have h0 : chi l A B t n = av (n + 1) fun x => t ^ score l A B n x :=
    (av_succ_of_dep fun x y h => by rw [score_dep l A B n x y h]).symm
  rw [h0, chiEnd, chiEnd, ← av_mul, ← av_mul, ← av_add, ← av_add, chi]
  congr 1; ext x
  exact step l A B t ht hAB n x

theorem chiEnd_of_lt {C : ℕ → Fin q} {n : ℕ} (h : n < l) : chiEnd l A B t C n = 0 := by
  have : ∀ x : ℕ → Fin q, ¬ Ends l C x n := fun x hx => by have := hx.1; omega
  simp only [chiEnd, this, if_false]
  simpa using av_mul n 0 (fun _ : ℕ → Fin q => 0)

open Classical in
/-- An occurrence of `D` that ends `s` letters before an occurrence of `C`. -/
theorem av_two (C D : ℕ → Fin q) {m s : ℕ} (hs : s < l) :
    av (m + l) (fun x => if Ends l C x (m + l) then
        (if Ends l D x (m + l - s) then t ^ score l A B (m + l - s) x else 0) else 0) =
      (if Shift l D C s then (q : ℂ)⁻¹ ^ s else 0) * chiEnd l A B t D (m + l - s) := by
  by_cases hj : l ≤ m + l - s
  swap
  · rw [chiEnd_of_lt l A B t (by omega), mul_zero]
    have : ∀ x : ℕ → Fin q, ¬ Ends l D x (m + l - s) := fun x hx => hj hx.1
    simp only [this, if_false, ite_self]
    simpa using av_mul (m + l) 0 (fun _ : ℕ → Fin q => 0)
  · set j := m + l - s with hjd
    have hml : m + l = j + s := by omega
    have hdep : Dep j fun x => if Ends l D x j then t ^ score l A B j x else (0:ℂ) := by
      intro x y h
      have h1 := ends_dep l D j x y h
      simp only [eq_iff_iff] at h1
      simp only [h1, score_dep l A B j x y h]
    have key : ∀ x : ℕ → Fin q, Ends l D x j →
        (Ends l C x (m + l) ↔ Shift l D C s ∧ ∀ i < s, x (j + i) = C (l - s + i)) := by
      intro x hx
      constructor
      · intro hC
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · rw [← hx.2 (i + s) hi, ← hC.2 i (by omega)]
          congr 1; omega
        · rw [← hC.2 (l - s + i) (by omega)]
          congr 1; omega
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, fun i hi => ?_⟩
        by_cases his : i + s < l
        · rw [← h1 i his, ← hx.2 (i + s) his]
          congr 1; omega
        · have := h2 (i + s - l) (by omega)
          rw [show l - s + (i + s - l) = i by omega] at this
          rw [← this]
          congr 1; omega
    by_cases hsh : Shift l D C s
    · rw [if_pos hsh, chiEnd, ← av_block j s hdep fun i => C (l - s + i), ← hml]
      congr 1; ext x
      by_cases hx : Ends l D x j
      · simp only [key x hx, hsh, true_and]
      · simp [hx]
    · rw [if_neg hsh, zero_mul]
      have : ∀ x : ℕ → Fin q, (if Ends l C x (m + l) then
          (if Ends l D x j then t ^ score l A B j x else 0) else (0:ℂ)) = 0 * 0 := by
        intro x
        by_cases hx : Ends l D x j
        · simp [key x hx, hsh]
        · simp [hx]
      simp only [this]
      rw [av_mul, zero_mul]

open Classical in
theorem telescope (ht : t ≠ 0) (hAB : ∃ i < l, A i ≠ B i) (m k : ℕ) (x : ℕ → Fin q) :
    t ^ score l A B (m + k) x = t ^ score l A B m x + ∑ s ∈ range k,
      ((1 - t⁻¹) * (if Ends l A x (m + k - s) then t ^ score l A B (m + k - s) x else 0) +
        (1 - t) * (if Ends l B x (m + k - s) then t ^ score l A B (m + k - s) x else 0)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ', ← add_assoc, step l A B t ht hAB (m + k) x, ih, add_assoc]
    congr 2
    refine sum_congr rfl fun s _ => ?_
    rw [show m + k + 1 - (s + 1) = m + k - s by omega]

open Classical in
theorem chiEnd_eq (ht : t ≠ 0) (hAB : ∃ i < l, A i ≠ B i) (C : ℕ → Fin q) (m : ℕ) :
    chiEnd l A B t C (m + l) = (q : ℂ)⁻¹ ^ l * chi l A B t m + ∑ s ∈ range l,
      ((1 - t⁻¹) * ((if Shift l A C s then (q : ℂ)⁻¹ ^ s else 0) * chiEnd l A B t A (m + l - s)) +
        (1 - t) * ((if Shift l B C s then (q : ℂ)⁻¹ ^ s else 0) * chiEnd l A B t B (m + l - s))) := by
  have hdep : Dep m fun x => t ^ score l A B m x := fun x y h => by simp only [score_dep l A B m x y h]
  have hmain : ∀ x : ℕ → Fin q, (if Ends l C x (m + l) then t ^ score l A B (m + l) x else 0) =
      (if ∀ i < l, x (m + i) = C i then t ^ score l A B m x else 0) + ∑ s ∈ range l,
        ((1 - t⁻¹) * (if Ends l C x (m + l) then
          (if Ends l A x (m + l - s) then t ^ score l A B (m + l - s) x else 0) else 0) +
        (1 - t) * (if Ends l C x (m + l) then
          (if Ends l B x (m + l - s) then t ^ score l A B (m + l - s) x else 0) else 0)) := by
    intro x
    have : Ends l C x (m + l) ↔ ∀ i < l, x (m + i) = C i := by
      simp [Ends]
    by_cases h : Ends l C x (m + l)
    · rw [if_pos h, if_pos (this.1 h), telescope l A B t ht hAB m l x]
      simp only [h, if_true]
    · rw [if_neg h, if_neg fun h' => h (this.2 h')]
      simp [h]
  rw [chiEnd]
  simp only [hmain]
  rw [av_add, av_block m l hdep, av_sum, chi]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  rw [av_add, av_mul, av_mul, av_two l A B t C A (mem_range.1 hs), av_two l A B t C B (mem_range.1 hs)]

end

end LittThreshold
