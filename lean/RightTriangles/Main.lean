import RightTriangles.Full

/-! # The main theorem -/

namespace RightTriangles

theorem step (k n : ℕ) (hk : 2 ≤ k) (hn : k ^ 2 ≤ n + 1) :
    T k (n + 2) + T k n = 2 * T k (n + 1) + 2 * (k * (k + 1)) + if n + 1 = k ^ 2 then 4 else 0 := by
  have h := second_diff k n
  have hn' : (k : ℤ) * k ≤ n + 1 := by rw [← sq]; exact_mod_cast hn
  rw [card_full k hk (by linarith)] at h
  have e : ((n : ℤ) + 2 = (k : ℤ) * k + 1) ↔ n + 1 = k ^ 2 := by
    rw [← sq]; constructor
    · intro h; have : ((n + 1 : ℕ) : ℤ) = ((k ^ 2 : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    · intro h; have : ((n + 1 : ℕ) : ℤ) = ((k ^ 2 : ℕ) : ℤ) := by rw [h]
      push_cast at this; linarith
  simp only [e] at h
  rw [T_eq, T_eq, T_eq]; push_cast; omega

/-- From `n = k²` on, `T k n` is a quadratic polynomial in `n`. -/
theorem quadratic (k : ℕ) (hk : 2 ≤ k) : ∃ b c : ℤ,
    (∀ n : ℕ, k ^ 2 ≤ n → (T k n : ℤ) = k * (k + 1) * n ^ 2 + b * n + c) ∧
    (T k (k ^ 2 - 1) : ℤ) = k * (k + 1) * ((k ^ 2 - 1 : ℕ) : ℤ) ^ 2 + b * ((k ^ 2 - 1 : ℕ) : ℤ) + c + 4 := by
  set m := k ^ 2 with hm
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow _ _ (by omega)
  let b : ℤ := T k (m + 1) - T k m - k * (k + 1) * (2 * m + 1)
  let c : ℤ := T k m - k * (k + 1) * m ^ 2 - b * m
  have h0 : (T k m : ℤ) = k * (k + 1) * m ^ 2 + b * m + c := by simp only [c]; ring
  have h1 : (T k (m + 1) : ℤ) = k * (k + 1) * ((m + 1 : ℕ) : ℤ) ^ 2 + b * ((m + 1 : ℕ) : ℤ) + c := by
    simp only [c, b]; push_cast; ring
  have hall : ∀ i : ℕ,
      (T k (m + i) : ℤ) = k * (k + 1) * ((m + i : ℕ) : ℤ) ^ 2 + b * ((m + i : ℕ) : ℤ) + c ∧
      (T k (m + i + 1) : ℤ) = k * (k + 1) * ((m + i + 1 : ℕ) : ℤ) ^ 2 + b * ((m + i + 1 : ℕ) : ℤ) + c := by
    intro i
    induction i with
    | zero => exact ⟨h0, h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have s := step k (m + i) hk (by omega)
      rw [if_neg (by omega)] at s
      have s' : (T k (m + i + 2) : ℤ) + T k (m + i) = 2 * T k (m + i + 1) + 2 * (k * (k + 1)) := by
        exact_mod_cast s
      have e : m + (i + 1) + 1 = m + i + 2 := by ring
      rw [e]
      have a := ih.1; have a' := ih.2
      push_cast at a a' ⊢
      linear_combination s' - a + 2 * a'
  refine ⟨b, c, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (hall i).1
  · obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have s := step k j hk (by omega)
    rw [if_pos (by omega)] at s
    have s' : (T k (j + 2) : ℤ) + T k j = 2 * T k (j + 1) + 2 * (k * (k + 1)) + 4 := by
      exact_mod_cast s
    rw [hj] at h0 h1
    have e : m - 1 = j := by omega
    rw [e]
    push_cast at h0 h1
    linear_combination s' + 2 * h0 - h1

/-- The recurrence holds for all `n > k² + 2`. -/
theorem recurrence (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : k ^ 2 + 2 < n) :
    (T k n : ℤ) = 3 * T k (n - 1) - 3 * T k (n - 2) + T k (n - 3) := by
  obtain ⟨b, c, h, -⟩ := quadratic k hk
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  rw [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega, Nat.add_sub_cancel,
    h _ (by omega), h (j + 2) (by omega), h (j + 1) (by omega), h j (by omega)]
  push_cast; ring

/-- It fails at `n = k² + 2`, where the right-hand side exceeds the left-hand side by 4. -/
theorem recurrence_fails (k : ℕ) (hk : 2 ≤ k) :
    (T k (k ^ 2 + 2) : ℤ) = 3 * T k (k ^ 2 + 1) - 3 * T k (k ^ 2) + T k (k ^ 2 - 1) - 4 := by
  obtain ⟨b, c, h, h'⟩ := quadratic k hk
  obtain ⟨j, hj⟩ : ∃ j, k ^ 2 = j + 1 :=
    ⟨k ^ 2 - 1, by have := Nat.one_le_pow 2 k (by omega); omega⟩
  rw [h _ (by omega), h (k ^ 2 + 1) (by omega), h (k ^ 2) le_rfl, h', hj]
  rw [Nat.add_sub_cancel]; push_cast; ring

end RightTriangles

#print axioms RightTriangles.quadratic
#print axioms RightTriangles.recurrence
#print axioms RightTriangles.recurrence_fails
