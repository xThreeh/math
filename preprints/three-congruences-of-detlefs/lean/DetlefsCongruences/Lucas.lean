import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import DetlefsCongruences.Sieve

/-! # The three functions modulo a prime, digit by digit

Lucas' theorem gives `C(A, B)` modulo a prime `p` from the digits of `A` and `B` in base `p`, and the same argument gives
`f(p m + d) ≡ f(m) f(d)` for the Franel numbers when `d < p`. The functions here compute these residues, and the
theorems say that they are right.
-/

namespace DetlefsCongruences

open Finset

/-- `C(d, k)` is `0` when `k > d`, so the sum may run further. -/
theorem franel_eq_sum {d N : ℕ} (h : d < N) : franel d = ∑ k ∈ range N, d.choose k ^ 3 := by
  unfold franel
  refine sum_subset (range_subset_range.2 (by omega)) fun k hk hk' => ?_
  simp only [mem_range] at hk hk'
  simp [Nat.choose_eq_zero_of_lt (show d < k by omega)]

theorem sum_range_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (p : ℕ) :
    ∀ N, ∑ k ∈ range (p * N), g k = ∑ i ∈ range N, ∑ r ∈ range p, g (p * i + r)
  | 0 => by simp
  | N + 1 => by
    rw [Nat.mul_succ, sum_range_add, sum_range_mul g p N, sum_range_succ]

/-- The Franel numbers satisfy Lucas' property: `f(p m + d) ≡ f(m) f(d)` modulo a prime `p`, for `d < p`. -/
theorem franel_digit {p : ℕ} (hp : p.Prime) (m d : ℕ) (hd : d < p) :
    (franel (p * m + d) : ZMod p) = franel m * franel d := by
  have := Fact.mk hp
  have hL : ∀ k, ((p * m + d).choose k : ZMod p) = d.choose (k % p) * m.choose (k / p) := by
    intro k
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * m + d) (k := k) (p := p)
    have h1 : (p * m + d) % p = d := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
    have h2 : (p * m + d) / p = m := by
      rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hd, add_zero]
    rw [h1, h2] at h
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  have hp0 := hp.pos
  rw [franel_eq_sum (show p * m + d < p * (m + 1) by nlinarith)]
  push_cast
  simp_rw [hL, sum_range_mul _ p (m + 1)]
  have hr : ∀ i, ∀ r ∈ range p, (d.choose ((p * i + r) % p) : ZMod p) * m.choose ((p * i + r) / p) =
      d.choose r * m.choose i := by
    intro i r hr
    rw [mem_range] at hr
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hp0, Nat.div_eq_of_lt hr, add_zero]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun r hr' => by rw [hr i r hr']]
  rw [franel_eq_sum (Nat.lt_succ_self m), franel_eq_sum hd]
  push_cast
  rw [sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun r _ => by ring

/-! The residues as elements of `ZMod p`. `Check.lean` proves that the program of `Program.lean` computes the same. -/

namespace Spec

/-- `C(a, b)` modulo `p`, for `b < p`: the falling product divided by `b!`. -/
def smallChoose (p a b : ℕ) : ZMod p :=
  (∏ i ∈ range b, ((a - i : ℕ) : ZMod p)) * (∏ i ∈ range b, ((i + 1 : ℕ) : ZMod p))⁻¹

theorem smallChoose_eq {p : ℕ} (hp : p.Prime) (a b : ℕ) (hb : b < p) :
    smallChoose p a b = a.choose b := by
  have := Fact.mk hp
  unfold smallChoose
  have h1 : (∏ i ∈ range b, ((a - i : ℕ) : ZMod p)) = (a.descFactorial b : ZMod p) := by
    rw [Nat.descFactorial_eq_prod_range]; push_cast; rfl
  have h2 : (∏ i ∈ range b, ((i + 1 : ℕ) : ZMod p)) = (b.factorial : ZMod p) := by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  have h3 : Nat.Coprime b.factorial p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).2 ((Nat.Prime.dvd_factorial hp).not.2 (by omega))).symm
  rw [h1, h2, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [mul_comm, ← mul_assoc, mul_comm _ (b.factorial : ZMod p), ZMod.coe_mul_inv_eq_one _ h3, one_mul]

/-- `C(A, B)` modulo `p` by Lucas' theorem. -/
def lucasChoose (p : ℕ) (A B : ℕ) : ZMod p :=
  if h : A = 0 ∨ p < 2 then (if B = 0 then 1 else 0)
  else smallChoose p (A % p) (B % p) * lucasChoose p (A / p) (B / p)
termination_by A
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem lucasChoose_eq {p : ℕ} (hp : p.Prime) (A B : ℕ) : lucasChoose p A B = A.choose B := by
  have := Fact.mk hp
  induction A using Nat.strong_induction_on generalizing B with
  | _ A ih =>
    rw [lucasChoose]
    split_ifs with h hB
    · rcases h with rfl | h
      · subst hB; simp
      · exact absurd hp.two_le (by omega)
    · rcases h with rfl | h
      · simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hB)]
      · exact absurd hp.two_le (by omega)
    · push_neg at h
      rw [smallChoose_eq hp _ _ (Nat.mod_lt _ hp.pos), ih _ (Nat.div_lt_self (by omega) hp.one_lt)]
      have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := A) (k := B) (p := p)
      exact_mod_cast ((ZMod.natCast_eq_natCast_iff _ _ _).2 this).symm

/-- After `i` steps, `C(d, i)` and `∑_{k ≤ i} C(d, k) ^ 3` modulo `p`, with `C(d, i + 1) = C(d, i) (d - i) / (i + 1)`. -/
def franelStep (p d : ℕ) : ℕ → ZMod p × ZMod p
  | 0 => (1, 1)
  | i + 1 =>
    let s := franelStep p d i
    let c := s.1 * ((d - i : ℕ) : ZMod p) * ((i + 1 : ℕ) : ZMod p)⁻¹
    (c, s.2 + c ^ 3)

/-- `f(d)` modulo `p`, for `d < p`. -/
def smallFranel (p d : ℕ) : ZMod p := (franelStep p d d).2

theorem franelStep_eq {p d : ℕ} (hp : p.Prime) (hd : d < p) :
    ∀ i, i ≤ d → franelStep p d i = (((d.choose i : ℕ) : ZMod p), ∑ k ∈ range (i + 1), (d.choose k : ZMod p) ^ 3)
  | 0, _ => by simp [franelStep]
  | i + 1, hi => by
    have := Fact.mk hp
    rw [franelStep.eq_2, franelStep_eq hp hd i (by omega)]
    have hu : Nat.Coprime (i + 1) p :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)).symm
    have hc : (d.choose i : ZMod p) * ((d - i : ℕ) : ZMod p) * ((i + 1 : ℕ) : ZMod p)⁻¹ =
        d.choose (i + 1) := by
      have e : ((d.choose (i + 1) : ℕ) : ZMod p) * ((i + 1 : ℕ) : ZMod p) = (d.choose i : ZMod p) * ((d - i : ℕ) : ZMod p) := by
        exact_mod_cast congrArg (fun x : ℕ => (x : ZMod p)) (Nat.choose_succ_right_eq d i)
      rw [← e, mul_assoc, ZMod.coe_mul_inv_eq_one _ hu, mul_one]
    simp only [hc, sum_range_succ (n := i + 1)]

theorem smallFranel_eq {p d : ℕ} (hp : p.Prime) (hd : d < p) : smallFranel p d = franel d := by
  rw [smallFranel, franelStep_eq hp hd d le_rfl, franel]
  push_cast; rfl

/-- `f(m)` modulo `p`, digit by digit. -/
def lucasFranel (p : ℕ) (m : ℕ) : ZMod p :=
  if h : m = 0 ∨ p < 2 then 1
  else smallFranel p (m % p) * lucasFranel p (m / p)
termination_by m
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem lucasFranel_eq {p : ℕ} (hp : p.Prime) (m : ℕ) : lucasFranel p m = franel m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [lucasFranel]
    split_ifs with h
    · rcases h with rfl | h
      · simp [franel]
      · exact absurd hp.two_le (by omega)
    · push_neg at h
      rw [smallFranel_eq hp (Nat.mod_lt _ hp.pos), ih _ (Nat.div_lt_self (by omega) hp.one_lt)]
      conv_rhs => rw [← Nat.div_add_mod m p]
      rw [franel_digit hp _ _ (Nat.mod_lt _ hp.pos), mul_comm]

end Spec

end DetlefsCongruences
