import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic

/-! # The sieve for the congruences of Detlefs -/

namespace DetlefsCongruences

open Finset

/-- The Franel number `∑ C(n, k) ^ 3`. -/
def franel (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), n.choose k ^ 3

theorem choose_mul_mul {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (p * a).choose (p * b) ≡ a.choose b [MOD p] := by
  have := Fact.mk hp
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * a) (k := p * b) (p := p)
  simpa [Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.pos] using h

theorem choose_not_dvd {p : ℕ} (hp : p.Prime) (a k : ℕ) (hk : ¬ p ∣ k) :
    (p * a).choose k ≡ 0 [MOD p] := by
  have := Fact.mk hp
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * a) (k := k) (p := p)
  have h0 : (0 : ℕ).choose (k % p) = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero fun h => hk (Nat.dvd_of_mod_eq_zero h))
  simpa [Nat.mul_mod_right, h0] using h

/-- `C(3pm, pm) ≡ C(3m, m)` and `C(4pm, pm) ≡ C(4m, m)` modulo `p`, for every factor `c`. -/
theorem choose_reduce {p : ℕ} (hp : p.Prime) (c m : ℕ) :
    (c * (p * m)).choose (p * m) ≡ (c * m).choose m [MOD p] := by
  have h := choose_mul_mul hp (c * m) m
  rwa [Nat.mul_left_comm] at h

/-- `f(pm) ≡ f(m)` modulo `p` for the Franel numbers. -/
theorem franel_reduce {p : ℕ} (hp : p.Prime) (m : ℕ) : franel (p * m) ≡ franel m [MOD p] := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold franel
  push_cast
  symm
  refine sum_of_injOn (fun k => p * k) ?_ ?_ ?_ ?_
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro k hk
    simp only [coe_range, Set.mem_Iio] at hk ⊢
    have := Nat.mul_le_mul_left p (Nat.lt_succ_iff.mp hk)
    omega
  · intro k hk hn
    have hd : ¬ p ∣ k := by
      rintro ⟨j, rfl⟩
      refine hn ⟨j, ?_, rfl⟩
      simp only [coe_range, Set.mem_Iio, mem_range] at hk ⊢
      have := Nat.le_of_mul_le_mul_left (Nat.lt_succ_iff.mp hk) hp.pos
      omega
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (choose_not_dvd hp m k hd)
    simp [h]
  · intro k _
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (choose_mul_mul hp m k)
    simp only [h]

/-- The sieve. If `F(pm) ≡ F(m)` modulo every prime `p`, a solution `n` of `F(n) ≡ c` modulo `n ^ 3`
satisfies `F(n / p) ≡ c` modulo `p` for every prime divisor `p` of `n`. -/
theorem sieve {F : ℕ → ℕ} (hF : ∀ p m, p.Prime → F (p * m) ≡ F m [MOD p]) {n c p : ℕ}
    (h : F n ≡ c [MOD n ^ 3]) (hp : p.Prime) (hd : p ∣ n) : F (n / p) ≡ c [MOD p] := by
  have h1 : F n ≡ c [MOD p] := h.of_dvd (hd.trans (dvd_pow_self n (by norm_num)))
  have h2 := hF p (n / p) hp
  rw [Nat.mul_div_cancel' hd] at h2
  exact h2.symm.trans h1

theorem franel_sieve {n p : ℕ} (h : franel n ≡ 2 [MOD n ^ 3]) (hp : p.Prime) (hd : p ∣ n) :
    franel (n / p) ≡ 2 [MOD p] :=
  sieve (fun _ m hq => franel_reduce hq m) h hp hd

theorem three_sieve {n p : ℕ} (h : (3 * n).choose n ≡ 3 [MOD n ^ 3]) (hp : p.Prime) (hd : p ∣ n) :
    (3 * (n / p)).choose (n / p) ≡ 3 [MOD p] :=
  sieve (F := fun n => (3 * n).choose n) (fun _ m hq => choose_reduce hq 3 m) h hp hd

theorem four_sieve {n p : ℕ} (h : (4 * n).choose n ≡ 4 [MOD n ^ 3]) (hp : p.Prime) (hd : p ∣ n) :
    (4 * (n / p)).choose (n / p) ≡ 4 [MOD p] :=
  sieve (F := fun n => (4 * n).choose n) (fun _ m hq => choose_reduce hq 4 m) h hp hd

/-- Every prime satisfies the first congruence. -/
theorem franel_prime {p : ℕ} (hp : p.Prime) : franel p ≡ 2 [MOD p ^ 3] := by
  unfold franel
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [sum_range_succ, sum_range_succ']
  have h : ∑ k ∈ range q, (q + 1).choose (k + 1) ^ 3 ≡ 0 [MOD (q + 1) ^ 3] := by
    refine (Nat.modEq_zero_iff_dvd).2 (dvd_sum fun k hk => pow_dvd_pow_of_dvd ?_ 3)
    have := mem_range.1 hk
    exact hp.dvd_choose_self (by omega) (by omega)
  simpa using (h.add_right 1).add_right 1

end DetlefsCongruences
