import ZeilbergerUnfairBet.Threshold.Approx
import ZeilbergerUnfairBet.Fixed.Link

/-!
# The second moment of the number of occurrences

The variance of `a N_A + b N_B` is not negative. This gives `g ^ 2 < T ^ 2` for every bet that is not fair.
-/

open Finset Function LittThreshold Filter

namespace LittFixed

set_option linter.unusedSectionVars false

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q}

open Classical in
/-- An occurrence at the end of the first `n` letters. -/
noncomputable def ind (l : ℕ) (C : ℕ → Fin q) (n : ℕ) (x : ℕ → Fin q) : ℝ := if Ends l C x n then 1 else 0

open Classical in
/-- The indicator of an overlap. -/
noncomputable def sh (l : ℕ) (D C : ℕ → Fin q) (s : ℕ) : ℝ := if Shift l D C s then 1 else 0

theorem av_const (n : ℕ) (c : ℂ) : av n (fun _ : ℕ → Fin q => c) = c :=
  av_of_dep (n := 0) (Nat.zero_le _) (fun _ _ _ => rfl)

theorem ind_dep (C : ℕ → Fin q) (n : ℕ) : Dep n (ind l C n) := by
  intro x y h
  have := ends_dep l C n x y h
  simp only [eq_iff_iff] at this
  by_cases h1 : Ends l C x n
  · simp [ind, h1, this.1 h1]
  · have h2 : ¬ Ends l C y n := fun h2 => h1 (this.2 h2)
    simp [ind, h1, h2]

theorem av_ind_mul (C : ℕ → Fin q) (m : ℕ) {f : (ℕ → Fin q) → ℂ} (hf : Dep m f) :
    av (m + l) (fun x => ind l C (m + l) x * f x) = c0 q l * av m f := by
  classical
  have h := av_block m l hf C
  rw [show ((c0 q l : ℝ) : ℂ) = (q:ℂ)⁻¹ ^ l by rw [c0]; push_cast; rfl, ← h]
  refine congrArg _ (funext fun x => ?_)
  have : Ends l C x (m + l) ↔ ∀ i < l, x (m + i) = C i := by simp [Ends]
  simp only [ind, this]
  split_ifs <;> simp

theorem av_ind (C : ℕ → Fin q) (m : ℕ) : av (m + l) (fun x => (ind l C (m + l) x : ℂ)) = c0 q l := by
  have := av_ind_mul (l := l) C m (f := fun _ => 1) (fun _ _ _ => rfl)
  simpa [av_const] using this

theorem av_ind_ind (C D : ℕ → Fin q) {m s : ℕ} (hs : s < l) (hm : l ≤ m) :
    av (m + l) (fun x => (ind l C (m + l) x : ℂ) * ind l D (m + l - s) x) = c0 q l * (sh l D C s * ((q:ℝ)⁻¹) ^ s : ℝ) := by
  classical
  have h := av_two l (A := C) (B := D) (t := 1) C D (m := m) hs
  have h2 : chiEnd l C D 1 D (m + l - s) = c0 q l := by
    obtain ⟨k, hk⟩ : ∃ k, m + l - s = k + l := ⟨m - s, by omega⟩
    rw [hk, ← av_ind D k, chiEnd]
    refine congrArg _ (funext fun x => ?_)
    simp only [ind, one_zpow]; split_ifs <;> simp
  rw [h2] at h
  have e : (fun x : ℕ → Fin q => (ind l C (m + l) x : ℂ) * ind l D (m + l - s) x) = fun x =>
      if Ends l C x (m + l) then (if Ends l D x (m + l - s) then (1:ℂ) ^ score l C D (m + l - s) x else 0) else 0 := by
    funext x; simp only [ind, one_zpow]; split_ifs <;> simp
  rw [e, h, sh]
  split_ifs <;> simp [mul_comm]

/-- The centred term. -/
noncomputable def ee (l : ℕ) (A B : ℕ → Fin q) (a b : ℝ) (n : ℕ) (x : ℕ → Fin q) : ℝ :=
  a * ind l A n x + b * ind l B n x - c0 q l * (a + b)

noncomputable def YY (l : ℕ) (A B : ℕ → Fin q) (a b : ℝ) (n : ℕ) (x : ℕ → Fin q) : ℝ := ∑ j ∈ range n, ee l A B a b (j + 1) x

theorem ee_dep (a b : ℝ) (n : ℕ) : Dep n (ee l A B a b n) := fun x y h => by
  simp only [ee, ind_dep A n x y h, ind_dep B n x y h]

theorem YY_dep (a b : ℝ) (n : ℕ) : Dep n (YY l A B a b n) := fun x y h => by
  refine sum_congr rfl fun j hj => ee_dep a b (j + 1) x y fun i hi => h i ?_
  have := mem_range.1 hj; omega

/-- The covariance at distance `s`. -/
noncomputable def cv (l : ℕ) (A B : ℕ → Fin q) (a b : ℝ) (s : ℕ) : ℝ :=
  c0 q l * (((q:ℝ)⁻¹) ^ s * (a ^ 2 * sh l A A s + b ^ 2 * sh l B B s + a * b * (sh l A B s + sh l B A s))) -
    (c0 q l * (a + b)) ^ 2

theorem av_ee (a b : ℝ) (m : ℕ) {f : (ℕ → Fin q) → ℂ} (hf : Dep m f) :
    av (m + l) (fun x => (ee l A B a b (m + l) x : ℂ) * f x) = 0 := by
  have e : (fun x : ℕ → Fin q => (ee l A B a b (m + l) x : ℂ) * f x) = fun x =>
      (a * (ind l A (m + l) x * f x) + b * (ind l B (m + l) x * f x)) + (-(c0 q l * (a + b)) : ℂ) * f x := by
    funext x; simp only [ee]; push_cast; ring
  rw [e, av_add, av_add, av_mul, av_mul, av_mul, av_ind_mul A m hf, av_ind_mul B m hf, av_of_dep (Nat.le_add_right m l) hf]
  ring

theorem av_ee_ee (a b : ℝ) {m s : ℕ} (hs : s < l) (hm : l ≤ m) :
    av (m + l) (fun x => (ee l A B a b (m + l) x : ℂ) * ee l A B a b (m + l - s) x) = cv l A B a b s := by
  obtain ⟨k, hk⟩ : ∃ k, m + l - s = k + l := ⟨m - s, by omega⟩
  have hi : ∀ C : ℕ → Fin q, av (m + l) (fun x => (ind l C (m + l - s) x : ℂ)) = c0 q l := fun C => by
    rw [av_of_dep (n := m + l - s) (by omega) (fun x y h => by simp only [ind_dep C _ x y h]), hk, av_ind]
  have e : (fun x : ℕ → Fin q => (ee l A B a b (m + l) x : ℂ) * ee l A B a b (m + l - s) x) = fun x =>
      ((((a ^ 2 : ℂ) * (ind l A (m + l) x * ind l A (m + l - s) x) + (b ^ 2 : ℂ) * (ind l B (m + l) x * ind l B (m + l - s) x)) +
        (a * b : ℂ) * (ind l A (m + l) x * ind l B (m + l - s) x)) + (a * b : ℂ) * (ind l B (m + l) x * ind l A (m + l - s) x)) +
      ((((-(c0 q l * (a + b)) * a : ℂ) * ind l A (m + l) x + (-(c0 q l * (a + b)) * b : ℂ) * ind l B (m + l) x) +
        ((-(c0 q l * (a + b)) * a : ℂ) * ind l A (m + l - s) x + (-(c0 q l * (a + b)) * b : ℂ) * ind l B (m + l - s) x)) +
        ((c0 q l * (a + b)) ^ 2 : ℂ)) := by
    funext x; simp only [ee]; push_cast; ring
  rw [e]
  simp only [av_add, av_mul, av_const, av_ind_ind _ _ hs hm, av_ind, hi, cv]
  push_cast; ring

/-- The step of the variance. -/
theorem av_YY (a b : ℝ) (hl : 0 < l) {m : ℕ} (hm : l ≤ m) :
    av (m + l) (fun x => (YY l A B a b (m + l) x : ℂ) ^ 2) =
      av (m + l - 1) (fun x => (YY l A B a b (m + l - 1) x : ℂ) ^ 2) + (2 * ∑ s ∈ range l, cv l A B a b s - cv l A B a b 0 : ℝ) := by
  have h1 : ∀ k x, YY l A B a b (m + k) x = YY l A B a b m x + ∑ s ∈ range k, ee l A B a b (m + k - s) x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ', ← add_assoc, YY, sum_range_succ, ← YY, ih, add_assoc]
      congr 2
      refine sum_congr rfl fun s _ => ?_
      rw [show m + k + 1 - (s + 1) = m + k - s by omega]
  have h2 : ∀ x, YY l A B a b (m + l) x = YY l A B a b (m + l - 1) x + ee l A B a b (m + l) x := by
    intro x
    obtain ⟨k, hk⟩ : ∃ k, m + l = k + 1 := ⟨m + l - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, YY, sum_range_succ, ← YY]
  have e : (fun x : ℕ → Fin q => (YY l A B a b (m + l) x : ℂ) ^ 2) = fun x =>
      ((YY l A B a b (m + l - 1) x : ℂ) ^ 2 + (2 * ((ee l A B a b (m + l) x : ℂ) * YY l A B a b m x) +
        2 * ∑ s ∈ range l, (ee l A B a b (m + l) x : ℂ) * ee l A B a b (m + l - s) x)) +
        (-1) * ((ee l A B a b (m + l) x : ℂ) * ee l A B a b (m + l - 0) x) := by
    funext x
    have h3 := h1 l x
    have h4 := h2 x
    rw [← mul_sum]
    have h5 : (YY l A B a b (m + l) x : ℂ) = YY l A B a b m x + ∑ s ∈ range l, (ee l A B a b (m + l - s) x : ℂ) := by
      rw [h3]; push_cast; rfl
    have h6 : (YY l A B a b (m + l) x : ℂ) = YY l A B a b (m + l - 1) x + ee l A B a b (m + l) x := by rw [h4]; push_cast; rfl
    rw [Nat.sub_zero]
    linear_combination (YY l A B a b (m + l) x + YY l A B a b (m + l - 1) x - 2 * (ee l A B a b (m + l) x : ℂ) + (ee l A B a b (m + l) x : ℂ)) * h6 +
      2 * (ee l A B a b (m + l) x : ℂ) * h5
  have hd : Dep (m + l - 1) fun x => (YY l A B a b (m + l - 1) x : ℂ) ^ 2 := fun x y h => by simp only [YY_dep a b _ x y h]
  rw [e, av_add, av_add, av_add, av_mul, av_mul, av_mul, av_sum, av_ee a b m (fun x y h => by simp only [YY_dep a b _ x y h]),
    av_ee_ee a b hl hm, sum_congr rfl fun s hs => av_ee_ee a b (mem_range.1 hs) hm, av_of_dep (by omega) hd]
  push_cast; ring

theorem av_nonneg (n : ℕ) (f : (ℕ → Fin q) → ℝ) (h : ∀ x, 0 ≤ f x) : 0 ≤ (av n fun x => (f x : ℂ)).re := by
  suffices ∃ r : ℝ, 0 ≤ r ∧ av n (fun x => (f x : ℂ)) = r by obtain ⟨r, h1, h2⟩ := this; rw [h2]; simpa using h1
  induction n generalizing f with
  | zero => exact ⟨_, h _, rfl⟩
  | succ n ih =>
    obtain ⟨r, h1, h2⟩ := ih (fun x => (q:ℝ)⁻¹ * ∑ a, f (update x n a)) fun x =>
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => h _)
    refine ⟨r, h1, ?_⟩
    rw [← h2, av]; push_cast; rfl

theorem cv_nonneg (a b : ℝ) (hl : 0 < l) : 0 ≤ 2 * ∑ s ∈ range l, cv l A B a b s - cv l A B a b 0 := by
  set I := 2 * ∑ s ∈ range l, cv l A B a b s - cv l A B a b 0 with hI
  set F : ℕ → ℝ := fun k => (av (l + l - 1 + k) fun x => (YY l A B a b (l + l - 1 + k) x : ℂ) ^ 2).re with hF
  have h1 : ∀ k, F k = F 0 + k * I := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := congrArg Complex.re (av_YY (A := A) (B := B) a b hl (m := l + k) (by omega))
      rw [show l + k + l = l + l - 1 + (k + 1) by omega, show l + l - 1 + (k + 1) - 1 = l + l - 1 + k by omega,
        Complex.add_re, Complex.ofReal_re, ← hI] at h2
      simp only [hF] at ih ⊢
      rw [h2, ih]; push_cast; ring
  have h3 : ∀ k, 0 ≤ F k := fun k => by
    have := av_nonneg (l + l - 1 + k) (fun x => YY l A B a b (l + l - 1 + k) x ^ 2) fun x => sq_nonneg _
    simpa [hF] using this
  by_contra h
  obtain ⟨k, hk⟩ := exists_nat_gt (F 0 / -I)
  rw [div_lt_iff₀ (by linarith)] at hk
  have := h3 k
  rw [h1] at this
  linarith

theorem sum_sh (u v : ℕ → Fin q) (hl : 0 < l) : ∑ s ∈ range l, ((q:ℝ)⁻¹) ^ s * sh l u v s = sh l u v 0 + vv l u v := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [sum_range_succ', vv, sum_range_succ', add_comm]
  congr 1
  · simp
  · simp only [lt_irrefl, false_and, if_false, add_zero]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : Shift (k + 1) u v (s + 1) <;> simp [sh, h]

theorem quad_nonneg (hl : 0 < l) (hAB : ∃ i < l, A i ≠ B i) (a b : ℝ) :
    c0 q l * (a + b) ^ 2 ≤ a ^ 2 * (1 + 2 * vv l A A) + b ^ 2 * (1 + 2 * vv l B B) + 2 * a * b * (vv l A B + vv l B A) := by
  have h := cv_nonneg (A := A) (B := B) a b hl
  have hc := c0_pos (q := q) (l := l)
  have s1 : ∀ C : ℕ → Fin q, sh l C C 0 = 1 := fun C => by simp [sh, Shift]
  have s2 : sh l A B 0 = 0 := by
    obtain ⟨i, hi, h1⟩ := hAB
    exact if_neg fun h2 => h1 (h2 i hi)
  have s3 : sh l B A 0 = 0 := by
    obtain ⟨i, hi, h1⟩ := hAB
    exact if_neg fun h2 => h1 (h2 i hi).symm
  have e : ∑ s ∈ range l, cv l A B a b s = c0 q l * (a ^ 2 * (1 + vv l A A) + b ^ 2 * (1 + vv l B B) + a * b * (vv l A B + vv l B A)) -
      l * (c0 q l * (a + b)) ^ 2 := by
    have h1 := sum_sh (q := q) A A hl
    have h2 := sum_sh (q := q) B B hl
    have h3 := sum_sh (q := q) A B hl
    have h4 := sum_sh (q := q) B A hl
    rw [s1] at h1 h2
    rw [s2, zero_add] at h3
    rw [s3, zero_add] at h4
    rw [← h1, ← h2, ← h3, ← h4]
    simp only [cv, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    congr 2
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [e, cv, s1, s1, s2, s3] at h
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have h5 : 0 ≤ c0 q l * ((a ^ 2 * (1 + 2 * vv l A A) + b ^ 2 * (1 + 2 * vv l B B) + 2 * a * b * (vv l A B + vv l B A)) -
      (2 * l - 1) * (c0 q l * (a + b) ^ 2)) := by
    refine h.trans (le_of_eq ?_); ring
  have h6 := nonneg_of_mul_nonneg_right h5 hc
  have h7 : 0 ≤ c0 q l * (a + b) ^ 2 := by positivity
  nlinarith

theorem det_pos (hl : 0 < l) (hAB : ∃ i < l, A i ≠ B i) (hg : gW l A B ≠ 0) :
    0 < (1 + 2 * vv l A A) * (1 + 2 * vv l B B) - (vv l A B + vv l B A) ^ 2 := by
  have hU := vv_nonneg l A A
  have hV := vv_nonneg l B B
  have hP := vv_nonneg l A B
  have hQ := vv_nonneg l B A
  have hc := c0_pos (q := q) (l := l)
  rw [gW] at hg
  set U := vv l A A
  set V := vv l B B
  set P := vv l A B
  set Q := vv l B A
  have h1 := quad_nonneg hl hAB (-(P + Q)) (1 + 2 * U)
  have h2 := quad_nonneg hl hAB (1 + 2 * V) (-(P + Q))
  have k1 : c0 q l * (-(P + Q) + (1 + 2 * U)) ^ 2 ≤ (1 + 2 * U) * ((1 + 2 * U) * (1 + 2 * V) - (P + Q) ^ 2) := by
    refine h1.trans (le_of_eq ?_); ring
  have k2 : c0 q l * (1 + 2 * V + -(P + Q)) ^ 2 ≤ (1 + 2 * V) * ((1 + 2 * U) * (1 + 2 * V) - (P + Q) ^ 2) := by
    refine h2.trans (le_of_eq ?_); ring
  by_contra h4
  · have h5 : (-(P + Q) + (1 + 2 * U)) ^ 2 ≤ 0 := by
      have : c0 q l * (-(P + Q) + (1 + 2 * U)) ^ 2 ≤ 0 := k1.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 h4))
      exact nonpos_of_mul_nonpos_right this hc
    have h6 : (1 + 2 * V + -(P + Q)) ^ 2 ≤ 0 := by
      have : c0 q l * (1 + 2 * V + -(P + Q)) ^ 2 ≤ 0 := k2.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 h4))
      exact nonpos_of_mul_nonpos_right this hc
    have h7 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h5 (sq_nonneg _))
    have h8 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h6 (sq_nonneg _))
    exact hg (by linarith)

theorem gap_pos (hl : 0 < l) (hAB : ∃ i < l, A i ≠ B i) (hg : gW l A B ≠ 0) : gW l A B ^ 2 < tW l A B := by
  have h := det_pos hl hAB hg
  rw [gW, tW]
  nlinarith [sq_nonneg (vv l A B - vv l B A)]

/-- The variance of the score grows. -/
theorem eW_pos (hl : 0 < l) (hAB : ∃ i < l, A i ≠ B i) (hg : gW l A B ≠ 0) : 0 < eW l A B := by
  have h := det_pos hl hAB hg
  have hU := vv_nonneg l A A
  have hV := vv_nonneg l B B
  have hP := vv_nonneg l A B
  have hQ := vv_nonneg l B A
  rw [eW]
  nlinarith [sq_nonneg (vv l A A - vv l B B)]

end LittFixed
