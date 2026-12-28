import ZeilbergerUnfairBet.Fixed.Decay
import ZeilbergerUnfairBet.Fixed.Far

/-!
# The characteristic function as powers of the step
-/

open Finset Function LittThreshold

namespace LittFixed

set_option linter.unusedSectionVars false

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q}

/-- The first `l` letters, as a word. -/
def res (l : ℕ) (A : ℕ → Fin q) : Fin l → Fin q := fun i => A i

/-- The last `l` of the first `n` letters. -/
def lst (l n : ℕ) (x : ℕ → Fin q) : Fin l → Fin q := fun i => x (n - l + i)

theorem ends_iff {n : ℕ} (h : l ≤ n) (C x : ℕ → Fin q) : Ends l C x n ↔ lst l n x = res l C := by
  constructor
  · intro ⟨_, h2⟩; funext i; exact h2 i i.2
  · intro h2; exact ⟨h, fun i hi => congrFun h2 ⟨i, hi⟩⟩

theorem lst_update {n : ℕ} (h : l ≤ n) (x : ℕ → Fin q) (a : Fin q) : lst l (n + 1) (update x n a) = push (lst l n x) a := by
  funext i
  simp only [lst, push]
  by_cases h2 : i.val + 1 < l
  · rw [dif_pos h2, update_of_ne (by omega)]; congr 1; omega
  · rw [dif_neg h2, show n + 1 - l + i.val = n by omega, update_self]

theorem lst_succ {n : ℕ} (h : l ≤ n) (x : ℕ → Fin q) : lst l (n + 1) x = push (lst l n x) (x n) := by
  rw [← lst_update h, update_eq_self]

theorem score_succ {n : ℕ} (h : l ≤ n) (x : ℕ → Fin q) :
    score l A B (n + 1) x = score l A B n x + sc (res l A) (res l B) (lst l (n + 1) x) := by
  classical
  simp only [score, sc, ends_iff (show l ≤ n + 1 by omega)]
  split_ifs <;> ring

theorem av_norm (n : ℕ) {f : (ℕ → Fin q) → ℂ} {K : ℝ} (h : ∀ x, ‖f x‖ ≤ K) : ‖av n f‖ ≤ K := by
  induction n generalizing f with
  | zero => exact h _
  | succ n ih =>
    refine ih fun x => ?_
    have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hq0]
    calc _ ≤ ∑ _c : Fin q, K := (norm_sum_le _ _).trans (sum_le_sum fun c _ => h _)
      _ = _ := by simp

theorem av_step {t : ℂ} (ht : t ≠ 0) (k : ℕ) (f : (Fin l → Fin q) → ℂ) :
    av (l + k) (fun x => t ^ score l A B (l + k) x * f (lst l (l + k) x)) =
      av l (fun x => t ^ score l A B l x * (stepC (res l A) (res l B) t ^ k) f (lst l l x)) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← add_assoc, av]
    have e : ∀ y, (stepC (res l A) (res l B) t ^ k * stepC (res l A) (res l B) t) f y =
        (stepC (res l A) (res l B) t ^ k) (stepC (res l A) (res l B) t f) y := fun _ => rfl
    simp only [e]
    rw [← ih]
    refine congrArg _ (funext fun x => ?_)
    have e2 : ∀ a, t ^ score l A B (l + k + 1) (update x (l + k) a) * f (lst l (l + k + 1) (update x (l + k) a)) =
        t ^ score l A B (l + k) x * (t ^ sc (res l A) (res l B) (push (lst l (l + k) x) a) * f (push (lst l (l + k) x) a)) := by
      intro a
      rw [score_succ (by omega), lst_update (by omega), score_dep l A B (l + k) (update x (l + k) a) x
        (fun i hi => update_of_ne (by omega) _ _), zpow_add₀ ht]
      ring
    simp only [e2]
    rw [stepC_apply, ← mul_sum]
    ring

theorem chi_step {t : ℂ} (ht : ‖t‖ = 1) (k : ℕ) : ‖chi l A B t (l + k)‖ ≤ ‖stepC (res l A) (res l B) t ^ k‖ := by
  have ht0 : t ≠ 0 := norm_pos_iff.1 (by rw [ht]; exact one_pos)
  have h := av_step (l := l) (A := A) (B := B) ht0 k (fun _ => 1)
  simp only [mul_one] at h
  rw [chi, h]
  refine av_norm l fun x => ?_
  rw [norm_mul, norm_zpow, ht, one_zpow, one_mul]
  refine (norm_le_pi_norm _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_))
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

theorem abs_score_le (n : ℕ) (x : ℕ → Fin q) : |score l A B n x| ≤ n := by
  classical
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [score]; push_cast
    rw [abs_le] at ih ⊢
    split_ifs <;> constructor <;> linarith [ih.1, ih.2]

/-- If the occurrences alternate, the score is bounded. -/
theorem score_bounded (h : ¬ Free (res l A) (res l B)) (k : ℕ) (x : ℕ → Fin q) : |score l A B (l + k) x| ≤ l + 1 := by
  rw [Free, not_not] at h
  obtain ⟨φ, h1, h2⟩ := h
  have h3 : ∀ k, score l A B (l + k) x = score l A B l x + (φ (lst l (l + k) x) - φ (lst l l x)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc, score_succ (by omega), ih, lst_succ (by omega), h2]; ring
  have h4 := abs_score_le (l := l) (A := A) (B := B) l x
  rw [h3]
  rw [abs_le] at h4 ⊢
  rcases h1 (lst l (l + k) x) with a | a <;> rcases h1 (lst l l x) with b | b <;> rw [a, b] <;> constructor <;> linarith [h4.1, h4.2]

end LittFixed
