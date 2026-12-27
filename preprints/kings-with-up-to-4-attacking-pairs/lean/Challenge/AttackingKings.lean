import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

namespace AttackingKings

open Finset

/-- Two different squares, written in reading order, share a side or a corner. -/
def Attack (p q : ℕ × ℕ) : Prop :=
  (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1

instance (p q : ℕ × ℕ) : Decidable (Attack p q) := by unfold Attack; infer_instance

/-- The number of attacking pairs of a set of squares. Each pair is counted once, in reading order. -/
def pairs (S : Finset (ℕ × ℕ)) : ℕ := ((S ×ˢ S).filter fun x => Attack x.1 x.2).card

/-- The occupied columns of a row. -/
def row (S : Finset (ℕ × ℕ)) (r : ℕ) : Finset ℕ := (S.filter fun p => p.1 = r).image Prod.snd

/-- The pairs of consecutive columns. -/
def inside (B : Finset ℕ) : ℕ := (B.filter fun x => x + 1 ∈ B).card

/-- The pairs of columns at distance at most one. -/
def between (A B : Finset ℕ) : ℕ :=
  ((A ×ˢ B).filter fun x => x.1 ≤ x.2 + 1 ∧ x.2 ≤ x.1 + 1).card

/-- The board with `r` rows and `n` columns. -/
def board (r n : ℕ) : Finset (ℕ × ℕ) := range r ×ˢ range n

/-- Placements on `r + 1` rows with `j` attacking pairs whose last row is `B`. -/
def f (n r : ℕ) (B : Finset ℕ) (j : ℕ) : ℕ :=
  ((board (r + 1) n).powerset.filter fun S => row S r = B ∧ pairs S = j).card

/-- Placements on `r + 1` rows with `j` attacking pairs. -/
def e (n r j : ℕ) : ℕ := ((board (r + 1) n).powerset.filter fun S => pairs S = j).card

/-- The first row. -/
theorem first_row (n : ℕ) {B : Finset ℕ} (hB : B ⊆ range n) (j : ℕ) :
    f n 0 B j = if j = inside B then 1 else 0 := by
  sorry

/-- The recurrence of the rows. The condition says that the terms with a negative number of pairs vanish. -/
theorem next_row (n r : ℕ) {B : Finset ℕ} (hB : B ⊆ range n) (j : ℕ) :
    f n (r + 1) B j = ∑ A ∈ (range n).powerset,
      if inside B + between A B ≤ j then f n r A (j - inside B - between A B) else 0 := by
  sorry

/-- The sum over the last row. -/
theorem last_row (n r j : ℕ) : e n r j = ∑ B ∈ (range n).powerset, f n r B j := by
  sorry

end AttackingKings
