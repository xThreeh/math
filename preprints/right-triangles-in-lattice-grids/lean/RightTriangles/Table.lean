import RightTriangles.Formula
import Mathlib.Tactic.IntervalCases

/-!
# The table of coefficients and the exact failures of the recurrence

The sums over divisors are evaluated by the kernel of Lean.
-/

open Finset

namespace RightTriangles

/-- The coefficients of `n` and `1` for `k = 1, ..., 20`. -/
def table : List (ℕ × ℤ × ℤ) :=
  [(1, 4, -2), (2, 26, -42), (3, 88, -240), (4, 228, -930), (5, 468, -2478), (6, 886, -6080),
   (7, 1480, -12216), (8, 2344, -23112), (9, 3516, -40434), (10, 5090, -67626),
   (11, 7016, -105016), (12, 9564, -162094), (13, 12572, -236518), (14, 16230, -337676),
   (15, 20656, -472672), (16, 25944, -650628), (17, 31908, -867546), (18, 38994, -1150518),
   (19, 46872, -1488128), (20, 56068, -1915562)]

theorem table_check : ∀ r ∈ table, ((r.1 * (r.1 + 1) + S r.1 (fun _ => 1) : ℕ) : ℤ) = r.2.1 ∧
    ((S r.1 (fun _ => 1) : ℕ) : ℤ) - (S r.1 id : ℕ) = r.2.2 := by
  decide +kernel

theorem table_correct : ∀ r ∈ table, ∀ n : ℕ, r.1 ^ 2 ≤ n →
    (T r.1 n : ℤ) = r.1 * (r.1 + 1) * n ^ 2 + r.2.1 * n + r.2.2 := by
  intro r hr n hn
  have hD : D r.1 = S r.1 fun _ => 1 := by rw [D_card, card_eq_sum_ones, ← sum_reps]
  have hE : E r.1 = S r.1 id := by rw [E_sum, ← sum_reps]; rfl
  obtain ⟨h1, h2⟩ := table_check r hr
  rw [coefficients _ _ hn, hD, hE, ← h1, ← h2]; push_cast; ring

/-- For `k = 1`, only two oblique triangles have the largest extent. -/
theorem two_of_largest_extent : {s ∈ obliques 1 | extent s = 2}.ncard = 2 := by
  have h := sum_reps 1 fun e => if e = 2 then 1 else 0
  have e : S 1 (fun e => if e = 2 then 1 else 0) = 2 := by decide +kernel
  rw [e, ← card_filter, ← Set.ncard_coe_finset,
    ← ((verts_inj 1).mono (coe_subset.2 (filter_subset _ _))).ncard_image] at h
  refine Eq.trans ?_ h
  congr 1; ext s
  simp only [← image_verts, Set.mem_ofPred_eq, Set.mem_image, mem_coe, mem_filter]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ⟨ht, by rwa [extent_verts ht] at h⟩, rfl⟩
  · rintro ⟨t, ⟨ht, h⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, by rwa [extent_verts ht]⟩

/-- Among the integers `n > 8`, the recurrence for `k = 3` fails exactly at `10` and `11`. -/
theorem failures_three (n : ℕ) (hn : 8 < n) :
    ((T 3 n : ℤ) = 3 * T 3 (n - 1) - 3 * T 3 (n - 2) + T 3 (n - 3)) ↔ n ≠ 10 ∧ n ≠ 11 := by
  by_cases h : 11 < n
  · exact ⟨fun _ => by omega, fun _ => recurrence 3 (by norm_num) n (by omega)⟩
  · simp only [T_sum]
    interval_cases n <;> decide +kernel

/-- Among the integers `n > 11`, the recurrence for `k = 4` fails exactly at `13`, `14`, `17` and
`18`. -/
theorem failures_four (n : ℕ) (hn : 11 < n) :
    ((T 4 n : ℤ) = 3 * T 4 (n - 1) - 3 * T 4 (n - 2) + T 4 (n - 3)) ↔
      n ≠ 13 ∧ n ≠ 14 ∧ n ≠ 17 ∧ n ≠ 18 := by
  by_cases h : 18 < n
  · exact ⟨fun _ => by omega, fun _ => recurrence 4 (by norm_num) n (by omega)⟩
  · simp only [T_sum]
    interval_cases n <;> decide +kernel

end RightTriangles

#print axioms RightTriangles.table_correct
#print axioms RightTriangles.failures_three
#print axioms RightTriangles.failures_four
