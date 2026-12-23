import ZetaTails.Basic

/-! # The recurrence of order seven -/

namespace ZetaTails

/-- The formula without divisions, except the last one. -/
theorem twice (j : ℕ) (hj : 1 ≤ j) :
    2 * a j = 6 * (j : ℤ) ^ 3 + 9 * j ^ 2 + 7 * j + 2 + 2 * ((j : ℤ) / 4) := by
  have : (2 : ℤ) ∣ 9 * (j : ℤ) ^ 2 + 7 * j := by
    rcases Int.even_or_odd' (j : ℤ) with ⟨m, h | h⟩ <;> rw [h]
    · exact ⟨18 * m ^ 2 + 7 * m, by ring⟩
    · exact ⟨18 * m ^ 2 + 25 * m + 8, by ring⟩
  rw [closed_form j hj]
  linarith [Int.mul_ediv_cancel' this]

/-- The same formula at `n - i`, in terms of the integer `n`. -/
theorem twice_sub (n i : ℕ) (x : ℤ) (hx : x = (n : ℤ) - i) (hi : i + 1 ≤ n) :
    2 * a (n - i) = 6 * x ^ 3 + 9 * x ^ 2 + 7 * x + 2 + 2 * (x / 4) := by
  have h := twice (n - i) (by omega)
  have e : ((n - i : ℕ) : ℤ) = x := by omega
  rw [e] at h
  exact h

/-- The polynomial identity behind the recurrence: `a0, …, a7` are the values at `x, …, x - 7`. -/
theorem identity (x a0 a1 a2 a3 a4 a5 a6 a7 : ℤ)
    (h0 : 2 * a0 = 6 * x ^ 3 + 9 * x ^ 2 + 7 * x + 2 + 2 * (x / 4))
    (h1 : 2 * a1 = 6 * (x - 1) ^ 3 + 9 * (x - 1) ^ 2 + 7 * (x - 1) + 2 + 2 * ((x - 1) / 4))
    (h2 : 2 * a2 = 6 * (x - 2) ^ 3 + 9 * (x - 2) ^ 2 + 7 * (x - 2) + 2 + 2 * ((x - 2) / 4))
    (h3 : 2 * a3 = 6 * (x - 3) ^ 3 + 9 * (x - 3) ^ 2 + 7 * (x - 3) + 2 + 2 * ((x - 3) / 4))
    (h4 : 2 * a4 = 6 * (x - 4) ^ 3 + 9 * (x - 4) ^ 2 + 7 * (x - 4) + 2 + 2 * ((x - 4) / 4))
    (h5 : 2 * a5 = 6 * (x - 5) ^ 3 + 9 * (x - 5) ^ 2 + 7 * (x - 5) + 2 + 2 * ((x - 5) / 4))
    (h6 : 2 * a6 = 6 * (x - 6) ^ 3 + 9 * (x - 6) ^ 2 + 7 * (x - 6) + 2 + 2 * ((x - 6) / 4))
    (h7 : 2 * a7 = 6 * (x - 7) ^ 3 + 9 * (x - 7) ^ 2 + 7 * (x - 7) + 2 + 2 * ((x - 7) / 4)) :
    a0 = 3 * a1 - 3 * a2 + a3 + a4 - 3 * a5 + 3 * a6 - a7 := by
  have d0 : x / 4 = (x - 4) / 4 + 1 := by clear * -; omega
  have d1 : (x - 1) / 4 = (x - 5) / 4 + 1 := by clear * -; omega
  have d2 : (x - 2) / 4 = (x - 6) / 4 + 1 := by clear * -; omega
  have d3 : (x - 3) / 4 = (x - 7) / 4 + 1 := by clear * -; omega
  have h : 2 * a0 = 2 * (3 * a1 - 3 * a2 + a3 + a4 - 3 * a5 + 3 * a6 - a7) := by
    linear_combination h0 - 3 * h1 + 3 * h2 - h3 - h4 + 3 * h5 - 3 * h6 + h7
      + 2 * d0 - 6 * d1 + 6 * d2 - 2 * d3
  exact mul_left_cancel₀ two_ne_zero h

/-- The recurrence with `-3 a (n-2)` holds for every `n ≥ 8`. -/
theorem recurrence (n : ℕ) (hn : 8 ≤ n) :
    a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + a (n - 4) - 3 * a (n - 5) + 3 * a (n - 6)
      - a (n - 7) :=
  identity n _ _ _ _ _ _ _ _ (twice n (by omega))
    (twice_sub n 1 _ (by norm_num) (by omega)) (twice_sub n 2 _ (by norm_num) (by omega))
    (twice_sub n 3 _ (by norm_num) (by omega)) (twice_sub n 4 _ (by norm_num) (by omega))
    (twice_sub n 5 _ (by norm_num) (by omega)) (twice_sub n 6 _ (by norm_num) (by omega))
    (twice_sub n 7 _ (by norm_num) (by omega))

/-- The recurrence printed in the entry, with `-a (n-2)`, fails for every `n ≥ 8`. -/
theorem printed_fails (n : ℕ) (hn : 8 ≤ n) :
    a n < 3 * a (n - 1) - a (n - 2) + a (n - 3) + a (n - 4) - 3 * a (n - 5) + 3 * a (n - 6)
      - a (n - 7) := by
  have h := recurrence n hn
  have : 0 < a (n - 2) := by
    rw [closed_form (n - 2) (by omega)]; positivity
  linarith

end ZetaTails

#print axioms ZetaTails.tail_eq
#print axioms ZetaTails.closed_form
#print axioms ZetaTails.recurrence
#print axioms ZetaTails.printed_fails
