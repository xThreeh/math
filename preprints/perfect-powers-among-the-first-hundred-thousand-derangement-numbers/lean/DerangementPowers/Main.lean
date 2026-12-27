import DerangementPowers.Walked

/-! # The theorem of the article -/

namespace DerangementPowers

/-- For `3 ≤ n ≤ 100 000`, the number `D(n)` of derangements of `n` elements is a perfect power only if `n = 4`. -/
theorem derangement_powers (n : ℕ) (h3 : 3 ≤ n) (hn : n ≤ 100000)
    (h : ∃ y k, 2 ≤ y ∧ 2 ≤ k ∧ numDerangements n = y ^ k) : n = 4 := by
  obtain ⟨y, k, hy, hk, hD⟩ := h
  by_contra h4
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · obtain rfl : n = 3 := by omega
    have h2 : numDerangements 3 = 2 := by decide
    have a : 2 ^ k ≤ y ^ k := Nat.pow_le_pow_left hy k
    have b : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  · exact walked h5 hn y k hy hk hD

end DerangementPowers
