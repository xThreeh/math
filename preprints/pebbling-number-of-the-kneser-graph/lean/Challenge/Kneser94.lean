section

namespace Kneser94

/-- Number of ones among the lowest `k` bits. -/
def pop : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => x % 2 + pop k (x / 2)

/-- `x` is the mask of a 4-subset of {0,...,8}. -/
def isV (x : Nat) : Bool := Nat.blt x 512 && Nat.beq (pop 9 x) 4

/-- Adjacency in K(9,4): both are 4-subsets and they are disjoint. -/
def Adj (a b : Nat) : Prop := isV a = true ∧ isV b = true ∧ a &&& b = 0

abbrev Config := Nat → Nat

/-- Take two pebbles from `a`, put one on `b`. -/
def move (C : Config) (a b : Nat) : Config :=
  fun x => if x = b then C b + 1 else if x = a then C a - 2 else C x

/-- Some sequence of legal moves puts a pebble on `r`. -/
inductive Solvable (r : Nat) : Config → Prop
  | here (C : Config) : 1 ≤ C r → Solvable r C
  | step (C : Config) (a b : Nat) : Adj a b → 2 ≤ C a → Solvable r (move C a b) → Solvable r C

/-- The 126 vertices. -/
def verts : List Nat := (List.range 512).filter isV

/-- Weighted sum of a configuration over a list of (vertex, weight). -/
def ws : List (Nat × Nat) → Config → Nat
  | [], _ => 0
  | (v, w) :: l, C => w * C v + ws l C

/-- Number of pebbles on the 126 vertices. -/
def size (C : Config) : Nat := ws (verts.map fun v => (v, 1)) C

end Kneser94

end

section

namespace Kneser94

/-- **π(K(9,4)) ≤ 131.** From any placement of at least 131 pebbles on the 126 vertices of the
Kneser graph K(9,4), a pebble can be moved to any chosen vertex. -/
theorem pebbling_le_131 (r : Nat) (hr : isV r = true) (C : Config) (h : 131 ≤ size C) :
    Solvable r C := by
  sorry

theorem number_of_vertices : verts.length = 126 := by
  sorry

end Kneser94

end
