import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic

namespace DetlefsCongruences

open Finset

/-- The Franel number `∑ C(n, k) ^ 3`. -/
def franel (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), n.choose k ^ 3

/-- `C(3pm, pm) ≡ C(3m, m)` and `C(4pm, pm) ≡ C(4m, m)` modulo `p`, for every factor `c`. -/
theorem choose_reduce {p : ℕ} (hp : p.Prime) (c m : ℕ) :
    (c * (p * m)).choose (p * m) ≡ (c * m).choose m [MOD p] := by
  sorry

/-- `f(pm) ≡ f(m)` modulo `p` for the Franel numbers. -/
theorem franel_reduce {p : ℕ} (hp : p.Prime) (m : ℕ) : franel (p * m) ≡ franel m [MOD p] := by
  sorry

theorem franel_sieve {n p : ℕ} (h : franel n ≡ 2 [MOD n ^ 3]) (hp : p.Prime) (hd : p ∣ n) :
    franel (n / p) ≡ 2 [MOD p] := by
  sorry

theorem three_sieve {n p : ℕ} (h : (3 * n).choose n ≡ 3 [MOD n ^ 3]) (hp : p.Prime) (hd : p ∣ n) :
    (3 * (n / p)).choose (n / p) ≡ 3 [MOD p] := by
  sorry

theorem four_sieve {n p : ℕ} (h : (4 * n).choose n ≡ 4 [MOD n ^ 3]) (hp : p.Prime) (hd : p ∣ n) :
    (4 * (n / p)).choose (n / p) ≡ 4 [MOD p] := by
  sorry

/-- Every prime satisfies the first congruence. -/
theorem franel_prime {p : ℕ} (hp : p.Prime) : franel p ≡ 2 [MOD p ^ 3] := by
  sorry

end DetlefsCongruences
