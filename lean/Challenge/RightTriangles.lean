import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

section

open Finset

namespace RightTriangles

/-- Three points form a right triangle if two of them, seen from the third, are in
perpendicular directions. -/
def IsRight (s : Finset (ℤ × ℤ)) : Prop :=
  ∃ P A B : ℤ × ℤ, s = {P, A, B} ∧ A ≠ P ∧ B ≠ P ∧
    (A.1 - P.1) * (B.1 - P.1) + (A.2 - P.2) * (B.2 - P.2) = 0

/-- The points `(x, y)` with `0 ≤ x ≤ n` and `0 ≤ y ≤ k`. -/
def grid (k n : ℕ) : Finset (ℤ × ℤ) := Icc 0 (n : ℤ) ×ˢ Icc 0 (k : ℤ)

open Classical in
/-- The number of right triangles with vertices in the grid. -/
noncomputable def T (k n : ℕ) : ℕ := #{s ∈ (grid k n).powersetCard 3 | IsRight s}

end RightTriangles

end

section

namespace RightTriangles

/-- From `n = k²` on, `T k n` is a quadratic polynomial in `n`. -/
theorem quadratic (k : ℕ) (hk : 2 ≤ k) : ∃ b c : ℤ,
    (∀ n : ℕ, k ^ 2 ≤ n → (T k n : ℤ) = k * (k + 1) * n ^ 2 + b * n + c) ∧
    (T k (k ^ 2 - 1) : ℤ) = k * (k + 1) * ((k ^ 2 - 1 : ℕ) : ℤ) ^ 2 + b * ((k ^ 2 - 1 : ℕ) : ℤ) + c + 4 := by
  sorry

/-- The recurrence holds for all `n > k² + 2`. -/
theorem recurrence (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : k ^ 2 + 2 < n) :
    (T k n : ℤ) = 3 * T k (n - 1) - 3 * T k (n - 2) + T k (n - 3) := by
  sorry

/-- It fails at `n = k² + 2`, where the right-hand side exceeds the left-hand side by 4. -/
theorem recurrence_fails (k : ℕ) (hk : 2 ≤ k) :
    (T k (k ^ 2 + 2) : ℤ) = 3 * T k (k ^ 2 + 1) - 3 * T k (k ^ 2) + T k (k ^ 2 - 1) - 4 := by
  sorry

end RightTriangles

end
