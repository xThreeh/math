import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

section

open Finset Filter Topology

namespace ZetaTails

/-- The sum of `1/h^4` over all `h > n`. -/
noncomputable def tail (n : ℕ) : ℝ := ∑' i : ℕ, 1 / ((i + n + 1 : ℕ) : ℝ) ^ 4

/-- The sequence: the integer part of the reciprocal of the tail. -/
noncomputable def a (n : ℕ) : ℤ := ⌊(tail n)⁻¹⌋

/-- `tail n` is the difference `ζ(4) - ∑_{h=1}^{n} 1/h^4`. -/
theorem tail_eq (n : ℕ) :
    tail n = (∑' h : ℕ, 1 / (h : ℝ) ^ 4) - ∑ h ∈ Icc 1 n, 1 / (h : ℝ) ^ 4 := by
  sorry

/-- The formula of the entry, for every `n ≥ 1`. -/
theorem closed_form (n : ℕ) (hn : 1 ≤ n) :
    a n = 3 * n ^ 3 + (9 * n ^ 2 + 7 * n) / 2 + 1 + n / 4 := by
  sorry

end ZetaTails

end

section

namespace ZetaTails

/-- The recurrence with `-3 a (n-2)` holds for every `n ≥ 8`. -/
theorem recurrence (n : ℕ) (hn : 8 ≤ n) :
    a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + a (n - 4) - 3 * a (n - 5) + 3 * a (n - 6)
      - a (n - 7) := by
  sorry

/-- The recurrence printed in the entry, with `-a (n-2)`, fails for every `n ≥ 8`. -/
theorem printed_fails (n : ℕ) (hn : 8 ≤ n) :
    a n < 3 * a (n - 1) - a (n - 2) + a (n - 3) + a (n - 4) - 3 * a (n - 5) + 3 * a (n - 6)
      - a (n - 7) := by
  sorry

end ZetaTails

end
