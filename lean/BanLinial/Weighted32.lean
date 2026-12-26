import BanLinial.Weighted

/-!
# Weighted power of a cycle with 32 vertices per zone (d = 31, s = 14, 17)

Here k = 8, W = 17, θ = 15. Every nonconstant window dies in 13 rounds (221 steps), and
after leaving a constant window no word can return to a constant window.
-/

namespace BanLinial

/-- One round for k = 8, W = 17. -/
def round32 : List (Nat × List Nat) := [
  (0, [8]), (1, [9]), (2, [10]), (3, [11]), (4, [12]), (5, [13]),
  (6, [14]), (7, [15]), (8, [16]), (9, [0]), (10, [1]), (11, [2]),
  (12, [3]), (13, [4]), (14, [5]), (15, [6]), (16, [7])
]

def rounds32 : Nat → List (Nat × List Nat)
  | 0 => []
  | n + 1 => round32 ++ rounds32 n

theorem turn32 : round32 = wwalk 8 17 0 := by decide +kernel
theorem walk32_13 : rounds32 13 = wwalk 8 221 0 := by decide +kernel

def G32 : Nat := (wmany 8 15 17).getD 15 0

set_option maxRecDepth 100000 in
theorem ends32 : ends 17 G32 (rest 17) (rounds32 13) (mask.full 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem holds32 : holds 17 G32 (mask.full 17) (tour 17 G32 (mask.full 17) round32 0) round32
    (tour 17 G32 (mask.full 17) round32 0) = true := by decide +kernel

theorem rigid32 (q : Nat) (_hq : 2 ≤ q) (b : Nat → Bool) (r : WRule 8 15 b)
    (per : ∀ i, b (i + 17 * q) = b i) (x y : Nat) : b x = b y := by
  have hd := ends32; rw [walk32_13] at hd
  have hs := holds32
  generalize tour 17 G32 (mask.full 17) round32 0 = B at hs
  rw [turn32] at hs
  exact wrigid_light (wlevel_wmany 8 15) hd hs r (by omega) per x y

theorem degree32_blow (t s d N : Nat) (ht : 1 ≤ t) (hd : d + 1 = t * 32) (hs : s / t + 1 = 15) (hsd : s ≤ d) :
    ∃ n, N ≤ n ∧ ∃ G : Graph n, G.Regular d ∧ G.Connected ∧
      (¬ ∃ p, G.Internal d s p) ∧ ¬ ∃ p, G.Internal d (d - s) p :=
  wlarge_graphs_even (k := 8) (θ := 15) (by omega) rigid32 ht hd hs hsd N

end BanLinial
