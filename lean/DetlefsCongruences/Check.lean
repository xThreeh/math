import Mathlib.FieldTheory.Finite.Basic
import DetlefsCongruences.Lucas
import DetlefsCongruences.Walk

/-! # The search is right

If the program of `Program.lean` answers `checkAll 100 = true`, no composite `n < 10 ^ 7` satisfies any of the three
congruences. The theorems here say that each function of the program computes what its name says.
-/

namespace DetlefsCongruences

open Finset

/-! ## Modulo a prime -/

theorem descMod_cast (m a : ℕ) : ∀ b, (descMod m a b : ZMod m) = ∏ i ∈ range b, ((a - i : ℕ) : ZMod m)
  | 0 => by simp [descMod]
  | b + 1 => by
    rw [descMod, prod_range_succ, ← descMod_cast m a b]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

theorem factMod_cast (m : ℕ) : ∀ b, (factMod m b : ZMod m) = ∏ i ∈ range b, ((i + 1 : ℕ) : ZMod m)
  | 0 => by simp [factMod]
  | b + 1 => by
    rw [factMod, prod_range_succ, ← factMod_cast m b]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

/-- `x ^ (p - 2)` is the inverse of `x` modulo a prime `p`. -/
theorem pow_sub_two {p : ℕ} (hp : p.Prime) {x : ZMod p} (hx : x ≠ 0) : x ^ (p - 2) = x⁻¹ := by
  have := Fact.mk hp
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [← pow_succ', show p - 2 + 1 = p - 1 by have := hp.two_le; omega, ZMod.pow_card_sub_one_eq_one hx]

theorem natCast_ne_zero {p i : ℕ} (h0 : 0 < i) (hi : i < p) : (i : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem smallChoose_cast {p : ℕ} (hp : p.Prime) (a b : ℕ) (hb : b < p) :
    (smallChoose p a b : ZMod p) = Spec.smallChoose p a b := by
  have := Fact.mk hp
  have h0 : (∏ i ∈ range b, ((i + 1 : ℕ) : ZMod p)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => natCast_ne_zero (by omega) (by rw [mem_range] at hi; omega)
  rw [smallChoose, Spec.smallChoose]
  simp only [ZMod.natCast_mod, Nat.cast_mul, powMod_cast, descMod_cast, factMod_cast, Nat.cast_one, one_mul,
    pow_sub_two hp h0]

theorem lucasChoose_cast {p : ℕ} (hp : p.Prime) (A B : ℕ) : (lucasChoose p A B : ZMod p) = Spec.lucasChoose p A B := by
  induction A using Nat.strong_induction_on generalizing B with
  | _ A ih =>
    rw [lucasChoose, Spec.lucasChoose]
    split_ifs with h hB
    · simp
    · simp
    · push_neg at h
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      rw [smallChoose_cast hp _ _ (Nat.mod_lt _ hp.pos), ih _ (Nat.div_lt_self (by omega) hp.one_lt)]

theorem franelStep_cast {p d : ℕ} (hp : p.Prime) (hd : d < p) : ∀ i, i ≤ d →
    ((franelStep p d i).1 : ZMod p) = (Spec.franelStep p d i).1 ∧
      ((franelStep p d i).2 : ZMod p) = (Spec.franelStep p d i).2
  | 0, _ => by simp [franelStep, Spec.franelStep]
  | i + 1, hi => by
    obtain ⟨h1, h2⟩ := franelStep_cast hp hd i (by omega)
    have hu := pow_sub_two hp (natCast_ne_zero (p := p) (i := i + 1) (by omega) (by omega))
    push_cast at hu
    refine ⟨?_, ?_⟩ <;>
      simp only [franelStep, Spec.franelStep, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_one, powMod_cast,
        one_mul, h1, h2, hu] <;> ring

theorem lucasFranel_cast {p : ℕ} (hp : p.Prime) (m : ℕ) : (lucasFranel p m : ZMod p) = franel m := by
  rw [← Spec.lucasFranel_eq hp]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [lucasFranel, Spec.lucasFranel]
    split_ifs with h
    · simp
    · push_neg at h
      have hd := Nat.mod_lt m hp.pos
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      rw [smallFranel, Spec.smallFranel, (franelStep_cast hp hd _ le_rfl).2, ih _ (Nat.div_lt_self (by omega) hp.one_lt)]

theorem lucasFranel_lt {p : ℕ} (hp : 0 < p) (m : ℕ) : lucasFranel p m < p := by
  rw [lucasFranel]; split_ifs <;> exact Nat.mod_lt _ hp

theorem lucasChoose_lt {p : ℕ} (hp : 0 < p) (A B : ℕ) : lucasChoose p A B < p := by
  rw [lucasChoose]; split_ifs <;> first | exact Nat.mod_lt _ hp | exact hp

/-- If `F(m) ≡ c` modulo `p`, `modP` gives `c % p`. -/
theorem modP_two {p m : ℕ} (hp : p.Prime) (h : franel m ≡ 2 [MOD p]) : modP 2 p m = 2 % p := by
  rw [modP, if_pos rfl, ← Nat.mod_eq_of_lt (lucasFranel_lt hp.pos m), ← ZMod.natCast_eq_natCast_iff',
    lucasFranel_cast hp]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h

theorem modP_choose {p m k : ℕ} (hp : p.Prime) (hk : k ≠ 2) (h : (k * m).choose m ≡ k [MOD p]) :
    modP k p m = k % p := by
  rw [modP, if_neg hk, ← Nat.mod_eq_of_lt (lucasChoose_lt hp.pos _ _), ← ZMod.natCast_eq_natCast_iff',
    lucasChoose_cast hp, Spec.lucasChoose_eq hp]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h

/-! ## The primes that divide `n` -/

theorem leastFrom_spec {n : ℕ} (hn : 2 ≤ n) : ∀ d, 2 ≤ d → (∀ e, 2 ≤ e → e < d → ¬ e ∣ n) →
    leastFrom n d ∣ n ∧ 2 ≤ leastFrom n d ∧ ∀ e, 2 ≤ e → e < leastFrom n d → ¬ e ∣ n := by
  intro d
  induction h : n + 1 - d using Nat.strong_induction_on generalizing d with
  | _ k ih =>
    intro hd hlow
    rw [leastFrom]
    split_ifs with h1 h2
    · refine ⟨dvd_rfl, hn, fun e he hen hdiv => ?_⟩
      by_cases hed : e < d
      · exact hlow e he hed hdiv
      · obtain ⟨f, hf⟩ := hdiv
        have hf2 : 2 ≤ f := by
          rcases Nat.lt_or_ge f 2 with h | h
          · interval_cases f <;> simp_all
          · exact h
        have hfd : f < d := by
          by_contra hfd; push_neg at hfd
          have : d * d ≤ e * f := Nat.mul_le_mul (by omega) hfd
          omega
        exact hlow f hf2 hfd ⟨e, by rw [hf, mul_comm]⟩
    · exact ⟨Nat.dvd_of_mod_eq_zero h2, hd, hlow⟩
    · have hdn : d ≤ n := by
        push_neg at h1
        exact le_trans (Nat.le_mul_of_pos_left d (by omega)) h1
      refine ih (n + 1 - (d + 1)) (by omega) (d + 1) rfl (by omega) fun e he hed hdiv => ?_
      rcases Nat.lt_or_ge e d with h | h
      · exact hlow e he h hdiv
      · obtain rfl : e = d := by omega
        exact h2 (Nat.mod_eq_zero_of_dvd hdiv)

theorem leastFrom_prime {n : ℕ} (hn : 2 ≤ n) : (leastFrom n 2).Prime ∧ leastFrom n 2 ∣ n := by
  obtain ⟨h1, h2, h3⟩ := leastFrom_spec hn 2 le_rfl (fun e he he2 => absurd he2 (by omega))
  refine ⟨Nat.prime_def_lt.2 ⟨h2, fun m hm hdm => ?_⟩, h1⟩
  by_contra hm1
  have hm0 : m ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hdm; omega
  exact h3 m (by omega) hm (hdm.trans h1)

theorem primesOf_spec : ∀ fuel n p, p ∈ primesOf fuel n → p.Prime ∧ p ∣ n
  | 0, _, _, h => by simp [primesOf] at h
  | fuel + 1, n, p, h => by
    rw [primesOf] at h
    split_ifs at h with hn
    · obtain ⟨hr, hrd⟩ := leastFrom_prime hn
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨hr, hrd⟩
      · obtain ⟨hp, hpd⟩ := primesOf_spec fuel _ p h
        refine ⟨hp, hpd.trans (Nat.div_dvd_of_dvd ?_)⟩
        obtain ⟨he, -⟩ := strip_spec hr.two_le n (by omega)
        exact ⟨_, he⟩
    · simp at h

/-! ## One number -/

theorem pow_three_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n) : p ^ (3 * (strip p n).1) ∣ n ^ 3 := by
  obtain ⟨he, -⟩ := strip_spec hp.two_le n hn
  rw [pow_mul']
  exact pow_dvd_pow_of_dvd ⟨(strip p n).2, he⟩ 3

theorem okN_two {n : ℕ} (hn : 2 ≤ n) (h : okN 2 n = true) : ¬ franel n ≡ 2 [MOD n ^ 3] := by
  intro hf
  simp only [okN, Bool.or_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
  · obtain ⟨hp, hd⟩ := primesOf_spec 64 n p hp
    exact h (modP_two hp (franel_sieve hf hp hd))
  · obtain ⟨hp, -⟩ := primesOf_spec 64 n p hp
    exact differs_two hp h (hf.of_dvd (pow_three_dvd hp (by omega)))

theorem okN_choose {n k : ℕ} (hk : k = 3 ∨ k = 4) (hn : 2 ≤ n) (h : okN k n = true) :
    ¬ (k * n).choose n ≡ k [MOD n ^ 3] := by
  intro hf
  have hk2 : k ≠ 2 := by omega
  simp only [okN, Bool.or_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
  · obtain ⟨hp, hd⟩ := primesOf_spec 64 n p hp
    exact h (modP_choose hp hk2 (sieve (F := fun n => (k * n).choose n) (fun _ m hq => choose_reduce hq k m) hf hp hd))
  · obtain ⟨hp, -⟩ := primesOf_spec 64 n p hp
    refine differs_choose hp hk2 h ?_
    rw [show (k - 1) * n + n = k * n by rcases hk with rfl | rfl <;> ring]
    exact hf.of_dvd (pow_three_dvd hp (by omega))

/-- What the search shows for one composite `n`. -/
def Good (n : ℕ) : Prop :=
  ¬ franel n ≡ 2 [MOD n ^ 3] ∧ ¬ (3 * n).choose n ≡ 3 [MOD n ^ 3] ∧ ¬ (4 * n).choose n ≡ 4 [MOD n ^ 3]

theorem checkFrom_sound (hi : ℕ) : ∀ n, checkFrom hi n = true → ∀ m, n ≤ m → m < hi → 2 ≤ m → ¬ m.Prime → Good m := by
  intro n
  induction h : hi - n using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    intro hc m hnm hm hm2 hmp
    rw [checkFrom] at hc
    split_ifs at hc with h1 h2
    · rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
      · simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h2
        rcases h2 with h2 | ⟨⟨h2, h3⟩, h4⟩
        · exact absurd (h2 ▸ (leastFrom_prime hm2).1) hmp
        · exact ⟨okN_two hm2 h2, okN_choose (Or.inl rfl) hm2 h3, okN_choose (Or.inr rfl) hm2 h4⟩
      · exact ih (hi - (n + 1)) (by omega) (n + 1) rfl hc m hlt hm hm2 hmp
    all_goals first | omega | exact absurd hc (by simp)

/-- The theorem of the article, given the answer of the program: no composite `n < 10 ^ 7` satisfies any of the
three congruences. -/
theorem detlefs_of_check (hc : checkAll 100 = true) (n : ℕ) (h2 : 2 ≤ n) (hn : n < 10 ^ 7) (hp : ¬ n.Prime) :
    ¬ franel n ≡ 2 [MOD n ^ 3] ∧ ¬ (3 * n).choose n ≡ 3 [MOD n ^ 3] ∧ ¬ (4 * n).choose n ≡ 4 [MOD n ^ 3] := by
  simp only [checkAll, List.all_eq_true, List.mem_range] at hc
  have hi := hc (n / 100000) (by omega)
  rw [part] at hi
  exact checkFrom_sound _ _ hi n (by omega) (by omega) h2 hp

end DetlefsCongruences
