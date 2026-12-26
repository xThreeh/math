namespace Erdos677

def lcm2 (n : Nat) : Nat := Nat.lcm (n + 1) (n + 2)

def lcm3 (n : Nat) : Nat := Nat.lcm (lcm2 n) (n + 3)

def lcm4 (n : Nat) : Nat := Nat.lcm (lcm3 n) (n + 4)

theorem erdos677_k2 (n m : Nat) (h : n < m) : lcm2 n ≠ lcm2 m := by
  sorry

theorem erdos677_k4_iff (n m : Nat) (hnm : n < m) :
    lcm4 n = lcm4 m ↔ n = 1 ∧ m = 2 := by
  sorry

theorem erdos677_k4_disjoint (n m : Nat) (h : n + 4 ≤ m) : lcm4 n ≠ lcm4 m := by
  sorry

end Erdos677
