import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

section

namespace EighteenLines

noncomputable def cap : ℝ := 2500/7499

end EighteenLines

end

section

namespace EighteenLines

open Finset

abbrev V := Fin 5 → ℝ

def dot (x y : V) : ℝ := ∑ i, x i * y i

end EighteenLines

end

section

namespace EighteenLines

open Finset

/-- **Eighteen lines and a plane.** If eighteen unit vectors in `ℝ⁵` have pairwise
inner products of absolute value at most `1/2`, then every 2-plane spanned by an
orthonormal pair `e1, e2` receives a projection of squared length above `2500/7499`
from one of them. -/
theorem eighteen_lines_plane (x : Fin 18 → V) (hx : ∀ i, dot (x i) (x i) = 1)
    (hxx : ∀ i j, i ≠ j → |dot (x i) (x j)| ≤ 1/2) (e1 e2 : V)
    (h11 : dot e1 e1 = 1) (h22 : dot e2 e2 = 1) (h12 : dot e1 e2 = 0) :
    ∃ i, cap < dot (x i) e1 ^ 2 + dot (x i) e2 ^ 2 := by
  sorry

end EighteenLines

end

section

namespace EighteenLines

open Finset

/-- **The constant cannot reach `0.478`.** There are eighteen unit vectors with pairwise inner products of absolute
value at most `1/2` and a plane on which every projection has squared length at most `85/178`. -/
theorem constant_le : ∃ (x : Fin 18 → V) (e1 e2 : V), (∀ i, dot (x i) (x i) = 1) ∧
    (∀ i j, i ≠ j → |dot (x i) (x j)| ≤ 1/2) ∧ dot e1 e1 = 1 ∧ dot e2 e2 = 1 ∧ dot e1 e2 = 0 ∧
    ∀ i, dot (x i) e1 ^ 2 + dot (x i) e2 ^ 2 ≤ 85/178 := by
  sorry

end EighteenLines

end
