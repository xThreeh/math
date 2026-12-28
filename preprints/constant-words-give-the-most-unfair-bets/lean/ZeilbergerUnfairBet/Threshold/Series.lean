import ZeilbergerUnfairBet.Threshold.Words

/-!
# The generating function of the characteristic function

With `t = (2 i τ - 1) / (2 i τ + 1)` the recurrences give `H ((1 - X) Φ - 1) = - q ^ (-l) X ^ l E Φ`.
-/

open Finset PowerSeries

namespace LittThreshold

variable {q : ℕ} [NeZero q] (l : ℕ) (A B : ℕ → Fin q)

open Classical in
/-- The overlaps `s` of `u` with `v`, for `0 < s < l`, each one with weight `q ^ (-s)`. -/
noncomputable def ov (u v : ℕ → Fin q) : PowerSeries ℂ :=
  mk fun s => if (0 < s ∧ s < l) ∧ Shift l u v s then (q : ℂ)⁻¹ ^ s else 0

/-- The point of the unit circle with `τ = cot (θ / 2) / 2`. -/
noncomputable def pt (τ : ℝ) : ℂ := (2 * Complex.I * τ - 1) / (2 * Complex.I * τ + 1)

/-- `1 / 2 + i τ`. -/
noncomputable def hp (τ : ℝ) : ℂ := 1 / 2 + Complex.I * τ

theorem hp_ne (τ : ℝ) : hp τ ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp [hp] at this

theorem pt_eq (τ : ℝ) : pt τ = - hp (-τ) / hp τ := by
  have h := hp_ne τ
  have h2 : 2 * Complex.I * τ + 1 = 2 * hp τ := by simp only [hp]; ring
  rw [pt, h2]
  field_simp
  simp only [hp]; push_cast; ring

theorem pt_ne (τ : ℝ) : pt τ ≠ 0 := by
  rw [pt_eq]
  exact div_ne_zero (neg_ne_zero.2 (hp_ne _)) (hp_ne _)

theorem one_sub_inv_pt (τ : ℝ) : (1 - (pt τ)⁻¹) * hp (-τ) = 1 := by
  have h := hp_ne τ
  have h' := hp_ne (-τ)
  rw [pt_eq]
  field_simp
  simp only [hp]; push_cast; ring

theorem one_sub_pt (τ : ℝ) : (1 - pt τ) * hp τ = 1 := by
  have h := hp_ne τ
  rw [pt_eq]
  field_simp
  simp only [hp]; push_cast; ring

theorem coeff_ov_mul (F : ℕ → ℂ) (hF : ∀ s, l ≤ s → F s = 0) (a : ℕ → ℂ) (m : ℕ) :
    coeff (m + l) (mk F * mk a) = ∑ s ∈ range l, F s * a (m + l - s) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  symm
  refine sum_subset (fun s hs => mem_range.2 (by have := mem_range.1 hs; omega)) fun s _ hs => ?_
  rw [hF s (by simpa using hs), zero_mul]

theorem coeff_mul_of_lt (F a : ℕ → ℂ) (ha : ∀ n, n < l → a n = 0) {n : ℕ} (hn : n < l) :
    coeff n (mk F * mk a) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  have := mem_antidiagonal.1 hp
  rw [coeff_mk, coeff_mk, ha p.2 (by omega), mul_zero]

/-- The generating function of `chi`. -/
noncomputable def chiS (t : ℂ) : PowerSeries ℂ := mk (chi l A B t)

/-- The generating function of `chiEnd`. -/
noncomputable def endS (t : ℂ) (D : ℕ → Fin q) : PowerSeries ℂ := mk (chiEnd l A B t D)

theorem chiS_eq {t : ℂ} (ht : t ≠ 0) (hAB : ∃ i < l, A i ≠ B i) :
    (1 - X) * chiS l A B t = 1 + (C (1 - t⁻¹) * endS l A B t A + C (1 - t) * endS l A B t B) := by
  have hl : 0 < l := by obtain ⟨i, hi, _⟩ := hAB; omega
  ext n
  cases n with
  | zero =>
    simp [chiS, endS, sub_mul, chi_zero, chiEnd_of_lt l A B t hl]
  | succ n =>
    simp only [chiS, endS, sub_mul, one_mul, map_sub, map_add, coeff_mk, coeff_succ_X_mul, coeff_C_mul, coeff_one,
      Nat.succ_ne_zero, if_false, zero_add, chi_succ l A B t ht hAB n]
    ring

open Classical in
theorem endS_eq {t : ℂ} (ht : t ≠ 0) (hAB : ∃ i < l, A i ≠ B i) (D : ℕ → Fin q) :
    endS l A B t D = C ((q : ℂ)⁻¹ ^ l) * X ^ l * chiS l A B t +
      (C (1 - t⁻¹) * ((C (if Shift l A D 0 then 1 else 0) + ov l A D) * endS l A B t A) +
        C (1 - t) * ((C (if Shift l B D 0 then 1 else 0) + ov l B D) * endS l A B t B)) := by
  have hl : 0 < l := by obtain ⟨i, hi, _⟩ := hAB; omega
  have hov : ∀ u : ℕ → Fin q, C (if Shift l u D 0 then (1:ℂ) else 0) + ov l u D =
      mk fun s => if s < l then (if Shift l u D s then (q : ℂ)⁻¹ ^ s else 0) else 0 := by
    intro u
    ext s
    rw [map_add, coeff_C, ov, coeff_mk, coeff_mk]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [hl]
    · by_cases h1 : s < l <;> by_cases h2 : Shift l u D s <;> simp [hs, hs.ne', h1, h2]
  rw [hov, hov]
  ext n
  by_cases hn : n < l
  · have h0 : ∀ E : ℕ → Fin q, ∀ n, n < l → chiEnd l A B t E n = 0 := fun E n h => chiEnd_of_lt l A B t h
    simp only [endS, map_add, coeff_C_mul, mul_assoc, coeff_X_pow_mul', coeff_mul_of_lt l _ _ (h0 _) hn,
      coeff_mk, h0 _ _ hn, if_neg (not_le.2 hn), mul_zero, add_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
    rw [Nat.add_comm l m]
    simp only [endS, chiS, map_add, coeff_C_mul, mul_assoc, coeff_X_pow_mul, coeff_mk]
    rw [coeff_ov_mul l _ (fun s hs => by simp [not_lt.2 hs]), coeff_ov_mul l _ (fun s hs => by simp [not_lt.2 hs]),
      chiEnd_eq l A B t ht hAB D m, sum_add_distrib, mul_sum, mul_sum]
    congr 2
    · refine sum_congr rfl fun s hs => by rw [if_pos (mem_range.1 hs)]
    · refine sum_congr rfl fun s hs => by rw [if_pos (mem_range.1 hs)]

/-- `(1 / 2 + i τ + U) (1 / 2 - i τ + V) - P Q`. -/
noncomputable def HS (τ : ℝ) : PowerSeries ℂ :=
  (C (hp τ) + ov l A A) * (C (hp (-τ)) + ov l B B) - ov l B A * ov l A B

/-- `1 + U + V - P - Q`. -/
noncomputable def ES : PowerSeries ℂ := 1 + ov l A A + ov l B B - ov l B A - ov l A B

/-- The exact formula for the generating function. -/
theorem HS_mul (hAB : ∃ i < l, A i ≠ B i) (τ : ℝ) :
    HS l A B τ * ((1 - X) * chiS l A B (pt τ) - 1) =
      -(C ((q : ℂ)⁻¹ ^ l) * X ^ l * ES l A B * chiS l A B (pt τ)) := by
  have ht := pt_ne τ
  have hA : Shift l A A 0 := fun i _ => rfl
  have hB : Shift l B B 0 := fun i _ => rfl
  have hBA : ¬ Shift l B A 0 := fun h => by
    obtain ⟨i, hi, hne⟩ := hAB; exact hne (h i hi).symm
  have hAB' : ¬ Shift l A B 0 := fun h => by
    obtain ⟨i, hi, hne⟩ := hAB; exact hne (h i hi)
  have e1 := endS_eq l A B ht hAB A
  have e2 := endS_eq l A B ht hAB B
  rw [if_pos hA, if_neg hBA] at e1
  rw [if_neg hAB', if_pos hB] at e2
  have e0 := chiS_eq l A B ht hAB
  have c1 : (C (1 - (pt τ)⁻¹) : PowerSeries ℂ) * C (hp (-τ)) = 1 := by rw [← map_mul, one_sub_inv_pt, map_one]
  have c2 : (C (1 - pt τ) : PowerSeries ℂ) * C (hp τ) = 1 := by rw [← map_mul, one_sub_pt, map_one]
  have c3 : (C (hp τ) : PowerSeries ℂ) + C (hp (-τ)) = 1 := by
    rw [← map_add, ← map_one (C (R := ℂ))]; congr 1; simp only [hp]; push_cast; ring
  simp only [map_one, map_zero, zero_add] at e1 e2
  rw [e0]
  simp only [HS, ES]
  set a := endS l A B (pt τ) A
  set b := endS l A B (pt τ) B
  set F := chiS l A B (pt τ)
  set U := ov l A A
  set V := ov l B B
  set P := ov l B A
  set Q := ov l A B
  set z := (C ((q : ℂ)⁻¹ ^ l) : PowerSeries ℂ) * X ^ l
  set x := (C (1 - (pt τ)⁻¹) : PowerSeries ℂ) * a with hx
  set y := (C (1 - pt τ) : PowerSeries ℂ) * b with hy
  set h1 := (C (hp τ) : PowerSeries ℂ)
  set h2 := (C (hp (-τ)) : PowerSeries ℂ)
  have f1 : (h1 + U) * x + P * y = - (z * F) := by
    have : a = h2 * x := by rw [hx]; linear_combination (-a) * c1
    linear_combination (-1 : PowerSeries ℂ) * e1 + this + x * c3
  have f2 : (h2 + V) * y + Q * x = - (z * F) := by
    have : b = h1 * y := by rw [hy]; linear_combination (-b) * c2
    linear_combination (-1 : PowerSeries ℂ) * e2 + this + y * c3
  linear_combination (h2 + V - Q) * f1 + (h1 + U - P) * f2 + (- (z * F)) * c3

end LittThreshold
