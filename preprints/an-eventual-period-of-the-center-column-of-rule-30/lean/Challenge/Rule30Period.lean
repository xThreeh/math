import Lean.Elab.Command

namespace Rule30Period

/-- Rule 30: `left xor (center or right)`. -/
def rule (a b c : Bool) : Bool := xor a (b || c)

/-- Rule 30 from a single black cell at position `0`: `cell t p` is the color (`true` is black)
of the cell at position `p` after `t` steps. -/
def cell : Nat → Int → Bool
  | 0, p => decide (p = 0)
  | t + 1, p => rule (cell t (p - 1)) (cell t p) (cell t (p + 1))

/-- The center column. -/
def center (t : Nat) : Bool := cell t 0

/-- **An eventual period needs `T + P > 262144`.** -/
theorem transient_add_period_gt (T P : Nat) (hP : 0 < P)
    (h : ∀ t, T ≤ t → center (t + P) = center t) : 262144 < T + P := by
  sorry

end Rule30Period
