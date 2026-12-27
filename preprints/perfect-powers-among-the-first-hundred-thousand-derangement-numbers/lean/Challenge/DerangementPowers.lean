import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.FieldTheory.Finite.Basic

namespace DerangementPowers

/-- `D(n + 1) = (n + 1) D(n) + (-1) ^ (n + 1)`, the recurrence of the residues. -/
theorem recurrence (n : ℕ) :
    (numDerangements (n + 1) : ℤ) = (n + 1) * numDerangements n + (-1) ^ (n + 1) := by
  sorry

/-- A perfect power is a power with a prime exponent `q`, and `2 ^ q` does not exceed it. -/
theorem prime_exponent {N z k : ℕ} (hz : 2 ≤ z) (hk : 2 ≤ k) (h : N = z ^ k) :
    ∃ q y, q.Prime ∧ 2 ≤ y ∧ N = y ^ q ∧ 2 ^ q ≤ N := by
  sorry

/-- A `q`-th power that `l` does not divide is `1` when raised to `(l - 1) / q` modulo `l`. -/
theorem residue {N y q l : ℕ} (hl : l.Prime) (hq : q ∣ l - 1) (h : N = y ^ q) (hd : ¬ l ∣ N) :
    N ^ ((l - 1) / q) ≡ 1 [MOD l] := by
  sorry

/-- The sieve. If every prime `q` with `2 ^ q ≤ N` has a prime `l` that contradicts `residue`, then `N` is
not a perfect power. -/
theorem not_power {N : ℕ}
    (h : ∀ q, q.Prime → 2 ^ q ≤ N →
      ∃ l, l.Prime ∧ q ∣ l - 1 ∧ ¬ l ∣ N ∧ ¬ N ^ ((l - 1) / q) ≡ 1 [MOD l]) :
    ¬ ∃ z k, 2 ≤ z ∧ 2 ≤ k ∧ N = z ^ k := by
  sorry

/-- The known power. -/
theorem four : numDerangements 4 = 3 ^ 2 := by
  sorry

/-- For `3 ≤ n ≤ 100 000`, the number `D(n)` of derangements of `n` elements is a perfect power only if `n = 4`. -/
theorem derangement_powers (n : ℕ) (h3 : 3 ≤ n) (hn : n ≤ 100000)
    (h : ∃ y k, 2 ≤ y ∧ 2 ≤ k ∧ numDerangements n = y ^ k) : n = 4 := by
  sorry

end DerangementPowers
