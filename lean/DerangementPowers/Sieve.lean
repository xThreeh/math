import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.FieldTheory.Finite.Basic

/-! # The sieve for perfect powers among the derangement numbers -/

namespace DerangementPowers

/-- `D(n + 1) = (n + 1) D(n) + (-1) ^ (n + 1)`, the recurrence of the residues. -/
theorem recurrence (n : ℕ) :
    (numDerangements (n + 1) : ℤ) = (n + 1) * numDerangements n + (-1) ^ (n + 1) := by
  rw [numDerangements_succ, pow_succ]; ring

/-- A perfect power is a power with a prime exponent `q`, and `2 ^ q` does not exceed it. -/
theorem prime_exponent {N z k : ℕ} (hz : 2 ≤ z) (hk : 2 ≤ k) (h : N = z ^ k) :
    ∃ q y, q.Prime ∧ 2 ≤ y ∧ N = y ^ q ∧ 2 ^ q ≤ N := by
  obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have hm : m ≠ 0 := by rintro rfl; omega
  have hy : 2 ≤ z ^ m := hz.trans (Nat.le_self_pow hm z)
  have hN : N = (z ^ m) ^ q := by rw [h, ← pow_mul, Nat.mul_comm]
  exact ⟨q, z ^ m, hq, hy, hN, hN ▸ Nat.pow_le_pow_left hy q⟩

/-- A `q`-th power that `l` does not divide is `1` when raised to `(l - 1) / q` modulo `l`. -/
theorem residue {N y q l : ℕ} (hl : l.Prime) (hq : q ∣ l - 1) (h : N = y ^ q) (hd : ¬ l ∣ N) :
    N ^ ((l - 1) / q) ≡ 1 [MOD l] := by
  have hy : ¬ l ∣ y := by
    intro hy
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · have := Nat.eq_zero_of_zero_dvd hq
      have := hl.two_le
      omega
    · exact hd (h ▸ dvd_pow hy hq0.ne')
  rw [h, ← pow_mul, Nat.mul_div_cancel' hq]
  have hc : IsCoprime (y : ℤ) l :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hy).symm
  have := Int.ModEq.pow_card_sub_one_eq_one hl hc
  exact (Int.natCast_modEq_iff).1 (by exact_mod_cast this)

/-- The sieve. If every prime `q` with `2 ^ q ≤ N` has a prime `l` that contradicts `residue`, then `N` is
not a perfect power. -/
theorem not_power {N : ℕ}
    (h : ∀ q, q.Prime → 2 ^ q ≤ N →
      ∃ l, l.Prime ∧ q ∣ l - 1 ∧ ¬ l ∣ N ∧ ¬ N ^ ((l - 1) / q) ≡ 1 [MOD l]) :
    ¬ ∃ z k, 2 ≤ z ∧ 2 ≤ k ∧ N = z ^ k := by
  rintro ⟨z, k, hz, hk, hN⟩
  obtain ⟨q, y, hq, -, hy, hle⟩ := prime_exponent hz hk hN
  obtain ⟨l, hl, hql, hd, hne⟩ := h q hq hle
  exact hne (residue hl hql hy hd)

/-- The known power. -/
theorem four : numDerangements 4 = 3 ^ 2 := by decide

end DerangementPowers
