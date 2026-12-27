import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

open Finset Filter Topology

namespace ZetaTails

/-- The sum of `1/h^5` over all `h > n`. -/
noncomputable def tail5 (n : ℕ) : ℝ := ∑' i : ℕ, 1 / ((i + n + 1 : ℕ) : ℝ) ^ 5

/-- The sequence: the integer part of the reciprocal of the tail. -/
noncomputable def b (n : ℕ) : ℤ := ⌊(tail5 n)⁻¹⌋

/-- `tail5 n` is the difference `ζ(5) - ∑_{h=1}^{n} 1/h^5`. -/
theorem tail5_eq (n : ℕ) :
    tail5 n = (∑' h : ℕ, 1 / (h : ℝ) ^ 5) - ∑ h ∈ Icc 1 n, 1 / (h : ℝ) ^ 5 := by
  sorry

/-- The formula of Xu, with `m = n + 1`, for every `n ≥ 3`. -/
theorem closed_form5 (n : ℕ) (hn : 3 ≤ n) (m : ℤ) (hm : m = n + 1) :
    b n = 4 * m ^ 4 - 8 * m ^ 3 + 9 * m ^ 2 - 5 * m + (m + 1) * (m - 2) / 3 := by
  sorry

/-- The empirical recurrence of the entry A248234 holds for every `n ≥ 10`. -/
theorem recurrence5 (n : ℕ) (hn : 10 ≤ n) :
    b n = 4 * b (n - 1) - 6 * b (n - 2) + 5 * b (n - 3) - 5 * b (n - 4) + 6 * b (n - 5) - 4 * b (n - 6)
      + b (n - 7) := by
  sorry

/-- The sequence A183861: `c 1 = 1` and `c k = k - 1 + ⌈(k^2 - 1)/3⌉` for `k > 1`. The ceiling of `(k^2 - 1)/3` is the
integer quotient of `k^2 + 1` by `3`. -/
def c (k : ℕ) : ℤ := if k = 1 then 1 else (k : ℤ) - 1 + ((k : ℤ) ^ 2 + 1) / 3

/-- The conjecture of Ferreira in the entry A248234 holds for every `n ≥ 2`. -/
theorem ferreira5 (n : ℕ) (hn : 2 ≤ n) :
    b n = (2 * n + 1) * ((n : ℤ) ^ 3 + ((n : ℤ) + 1) ^ 3) + c (n - 1) := by
  sorry

end ZetaTails
