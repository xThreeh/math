import BanLinial.Light

/-! The rounds of the pattern with 24 vertices, written out. -/

namespace BanLinial

/-- One round of the pattern with 24 vertices: a place and the digits that its rule fixes. -/
def round24 : List (Nat × List Nat) :=
  [(0, []), (1, [12]), (2, [13, 14]), (3, []), (4, [15]), (5, [16, 17]),
   (6, []), (7, [18, 19]), (8, [20]), (9, []), (10, [21]), (11, [22]),
   (12, [23, 0]), (13, [1]), (14, []), (15, [2, 3]), (16, [4]), (17, []),
   (18, [5, 6]), (19, []), (20, [7]), (21, [8, 9]), (22, [10]), (23, [11])]

/-- `k` rounds. -/
def rounds24 : Nat → List (Nat × List Nat)
  | 0 => []
  | k + 1 => round24 ++ rounds24 k

theorem walk24 : rounds24 12 = walk 24 T24 288 0 := by decide +kernel
theorem turn24 : round24 = walk 24 T24 24 0 := by decide +kernel

/-- The two computations for a threshold leave only constant periodic words. -/
theorem rigid24 {θ : Nat} (hd : ends 24 ((many θ 24).getD θ 0) (rest 24) (rounds24 12) (mask.full 24) = true)
    (hs : holds 24 ((many θ 24).getD θ 0) (mask.full 24) (tour 24 ((many θ 24).getD θ 0) (mask.full 24) round24 0)
      round24 (tour 24 ((many θ 24).getD θ 0) (mask.full 24) round24 0) = true)
    (b : Nat → Bool) (n : Nat) (hn : 0 < n) (r : Rule 24 24 θ T24 b) (per : ∀ i, b (i + n) = b i) (x y : Nat) : b x = b y := by
  rw [walk24] at hd
  generalize tour 24 ((many θ 24).getD θ 0) (mask.full 24) round24 0 = B at hs
  rw [turn24] at hs
  exact rigid_light (by decide) (level_many θ 24) hd hs r hn per x y

end BanLinial
