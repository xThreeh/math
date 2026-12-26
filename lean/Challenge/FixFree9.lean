import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

section

namespace FixFree

/-- A binary code `C : List (List Bool)` is fix-free (bifix-free) if all codewords are distinct
and no codeword is a prefix or suffix of any other codeword. -/
def IsFixFree (C : List (List Bool)) : Prop :=
  C.Nodup ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ (u <+: v) ∧ ¬ (u <:+ v)

end FixFree

end

section

namespace FixFree9

/-- **The 3/4 conjecture for maximum length 9.** Every list of lengths between 1 and 9 with Kraft sum at most 3/4
is the list of the lengths of a binary fix-free code. -/
theorem threeQuarters_nine (ls : List ℕ) (hb : ∀ l ∈ ls, 1 ≤ l ∧ l ≤ 9)
    (hk : (ls.map fun l => (1 / 2 : ℚ) ^ l).sum ≤ 3 / 4) :
    ∃ C : List (List Bool), FixFree.IsFixFree C ∧ C.map List.length = ls := by
  sorry

end FixFree9

end
