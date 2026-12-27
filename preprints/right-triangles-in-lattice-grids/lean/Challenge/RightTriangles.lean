import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.IntervalCases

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

section

open Finset

namespace RightTriangles

/-- A right triangle is oblique if none of its legs is parallel to an axis. -/
def IsOblique (s : Finset (ℤ × ℤ)) : Prop :=
  ∃ P A B : ℤ × ℤ, s = {P, A, B} ∧
    (A.1 - P.1) * (B.1 - P.1) + (A.2 - P.2) * (B.2 - P.2) = 0 ∧
    (A.1 ≠ P.1 ∧ A.2 ≠ P.2) ∧ B.1 ≠ P.1 ∧ B.2 ≠ P.2

/-- The oblique right triangles with vertices in the rows `0, ..., k`, one for each class up to
horizontal translation: the one whose leftmost vertex has abscissa `0`. -/
def obliques (k : ℕ) : Set (Finset (ℤ × ℤ)) :=
  {s | IsOblique s ∧ (∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ k) ∧ ∃ p ∈ s, p.1 = 0}

/-- The largest abscissa, which is the extent of a triangle whose smallest abscissa is `0`. -/
def extent (s : Finset (ℤ × ℤ)) : ℕ := s.sup fun p => p.1.toNat

/-- The number of oblique right triangles up to horizontal translation. -/
noncomputable def D (k : ℕ) : ℕ := (obliques k).ncard

/-- The sum of their extents. -/
noncomputable def E (k : ℕ) : ℕ := ∑ᶠ s ∈ obliques k, extent s

/-- The extent of an oblique right triangle in a strip of height `k` is at most `k² + 1`. -/
theorem extent_le (k : ℕ) : ∀ s ∈ obliques k, extent s ≤ k ^ 2 + 1 := by
  sorry

/-- Exactly four of them have this extent. -/
theorem four_of_largest_extent (k : ℕ) (hk : 2 ≤ k) :
    {s ∈ obliques k | extent s = k ^ 2 + 1}.ncard = 4 := by
  sorry

/-- The number of oblique triangles is a sum over the divisors of the products `i * j`. -/
theorem D_eq (k : ℕ) : D k = ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, ∑ _x ∈ (i * j).divisorsAntidiagonal,
    2 * ((k + 1 - max i j) + (k + 1 - (i + j))) := by
  sorry

/-- The sum of the extents. -/
theorem E_eq (k : ℕ) : E k = ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, ∑ x ∈ (i * j).divisorsAntidiagonal,
    2 * ((k + 1 - max i j) * (x.1 + x.2) + (k + 1 - (i + j)) * max x.1 x.2) := by
  sorry

/-- The number of right triangles for every `k` and `n`. -/
theorem T_formula (k n : ℕ) : T k n = k * (k + 1) * (n * (n + 1)) +
    ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, ∑ x ∈ (i * j).divisorsAntidiagonal,
      2 * ((k + 1 - max i j) * (n + 1 - (x.1 + x.2)) + (k + 1 - (i + j)) * (n + 1 - max x.1 x.2)) := by
  sorry

/-- The quadratic polynomial with its coefficients. -/
theorem coefficients (k n : ℕ) (hn : k ^ 2 ≤ n) :
    (T k n : ℤ) = k * (k + 1) * n ^ 2 + (k * (k + 1) + D k) * n + (D k - E k) := by
  sorry

/-- One step before, the number exceeds the polynomial by `4`. -/
theorem excess (k : ℕ) (hk : 2 ≤ k) :
    (T k (k ^ 2 - 1) : ℤ) = k * (k + 1) * ((k ^ 2 - 1 : ℕ) : ℤ) ^ 2 +
      (k * (k + 1) + D k) * ((k ^ 2 - 1 : ℕ) : ℤ) + (D k - E k) + 4 := by
  sorry

end RightTriangles

end

section

open Finset

namespace RightTriangles

/-- The coefficients of `n` and `1` for `k = 1, ..., 20`. -/
def table : List (ℕ × ℤ × ℤ) :=
  [(1, 4, -2), (2, 26, -42), (3, 88, -240), (4, 228, -930), (5, 468, -2478), (6, 886, -6080),
   (7, 1480, -12216), (8, 2344, -23112), (9, 3516, -40434), (10, 5090, -67626),
   (11, 7016, -105016), (12, 9564, -162094), (13, 12572, -236518), (14, 16230, -337676),
   (15, 20656, -472672), (16, 25944, -650628), (17, 31908, -867546), (18, 38994, -1150518),
   (19, 46872, -1488128), (20, 56068, -1915562)]

theorem table_correct : ∀ r ∈ table, ∀ n : ℕ, r.1 ^ 2 ≤ n →
    (T r.1 n : ℤ) = r.1 * (r.1 + 1) * n ^ 2 + r.2.1 * n + r.2.2 := by
  sorry

/-- For `k = 1`, only two oblique triangles have the largest extent. -/
theorem two_of_largest_extent : {s ∈ obliques 1 | extent s = 2}.ncard = 2 := by
  sorry

/-- Among the integers `n > 8`, the recurrence for `k = 3` fails exactly at `10` and `11`. -/
theorem failures_three (n : ℕ) (hn : 8 < n) :
    ((T 3 n : ℤ) = 3 * T 3 (n - 1) - 3 * T 3 (n - 2) + T 3 (n - 3)) ↔ n ≠ 10 ∧ n ≠ 11 := by
  sorry

/-- Among the integers `n > 11`, the recurrence for `k = 4` fails exactly at `13`, `14`, `17` and
`18`. -/
theorem failures_four (n : ℕ) (hn : 11 < n) :
    ((T 4 n : ℤ) = 3 * T 4 (n - 1) - 3 * T 4 (n - 2) + T 4 (n - 3)) ↔
      n ≠ 13 ∧ n ≠ 14 ∧ n ≠ 17 ∧ n ≠ 18 := by
  sorry

end RightTriangles

end
