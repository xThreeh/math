import Mathlib

section

open Equiv Finset

namespace HamiltonSquares

/-- `N` points are split into squares of Hamilton cycles: `k` cyclic orders `h i` of all the points,
and every pair of distinct points is at distance 1 or 2 in exactly one place of exactly one order. -/
def SqDec (N : ℕ) : Prop :=
  ∃ (k : ℕ) (h : Fin k → ZMod N → ZMod N), (∀ i, Function.Bijective (h i)) ∧
    ∀ a b : ZMod N, a ≠ b →
      ∃! p : Fin k × ZMod N × Fin 2,
        s(h p.1 p.2.1, h p.1 (p.2.1 + 1 + (p.2.2.val : ZMod N))) = s(a, b)

variable {V U : Type*}

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_73 : SqDec 73 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_77 : SqDec 77 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_81 : SqDec 81 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_85 : SqDec 85 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_89 : SqDec 89 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_93 : SqDec 93 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_117 : SqDec 117 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_121 : SqDec 121 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_133 : SqDec 133 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_145 : SqDec 145 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_153 : SqDec 153 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_161 : SqDec 161 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_165 : SqDec 165 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_209 : SqDec 209 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_221 : SqDec 221 := by
  sorry

end HamiltonSquares

end

section

namespace HamiltonSquares

theorem sqDec_253 : SqDec 253 := by
  sorry

end HamiltonSquares

end
