import Mathlib.Data.Nat.Factorization.Basic
import DerangementPowers.Sieve

/-! # A checker for the walk up to `n = 100 000`

The kernel walks the recurrence `D(m + 2) = (m + 1) (D(m) + D(m + 1))` modulo a fixed number `M` and, at each `n`,
checks a certificate that `D(n)` is not a perfect power. A certificate is a list of primes `p` with the exact power
`p ^ e` that divides `D(n)`, so that the exponent of a power divides every `e`, and, for each divisor `d ≥ 2` of the
greatest common divisor of the `e`, a prime `l` for which `D(n)` is not a `d`-th power residue. Most `n` have a prime
that divides `D(n)` exactly once, and need nothing else.
-/

namespace DerangementPowers

/-- `N` is not a perfect power. -/
def NotPower (N : ℕ) : Prop := ∀ z k, 2 ≤ z → 2 ≤ k → N ≠ z ^ k

/-- The primes below `317`, as the bits of a number. -/
def smallMask : ℕ := 21120004936653797289958996836891782508097199337656493839345182062015381233175407211930446342316

theorem small_mask : ∀ p < 317, smallMask.testBit p = true → 2 ≤ p ∧ Nat.gcd p (Nat.factorial (p - 1)) = 1 := by
  decide +kernel

/-- A prime test for numbers below `317 ^ 2`, with `F = 316!`. -/
def primeTest (F p : ℕ) : Bool := 2 ≤ p && p < 100489 && (Nat.gcd p F == 1 || (p < 317 && smallMask.testBit p))

theorem prime_of_coprime {p F : ℕ} (h2 : 2 ≤ p) (hF : (Nat.factorial (p - 1)) ∣ F) (hg : Nat.gcd p F = 1) :
    p.Prime := by
  by_contra hp
  have hm : p.minFac < p := (Nat.not_prime_iff_minFac_lt h2).1 hp
  have hd : p.minFac ∣ Nat.gcd p F :=
    Nat.dvd_gcd (Nat.minFac_dvd p) ((Nat.dvd_factorial (Nat.minFac_pos p) (by omega)).trans hF)
  rw [hg, Nat.dvd_one, Nat.minFac_eq_one_iff] at hd
  omega

theorem prime_of_test {p : ℕ} (h : primeTest (Nat.factorial 316) p = true) : p.Prime := by
  simp only [primeTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h2, hlt⟩, hg | ⟨hs, hb⟩⟩ := h
  swap
  · obtain ⟨h2', hg'⟩ := small_mask p hs hb
    exact prime_of_coprime h2' dvd_rfl hg'
  by_contra hp
  have hm := Nat.minFac_sq_le_self (by omega) hp
  have hm1 : p.minFac ≤ 316 := by
    by_contra h'
    have : 317 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hd : p.minFac ∣ Nat.gcd p (Nat.factorial 316) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hm1)
  rw [hg, Nat.dvd_one, Nat.minFac_eq_one_iff] at hd
  omega

/-- The exponent of a power divides the exact exponent of every prime. -/
theorem dvd_of_exact {N z k p e : ℕ} (hp : p.Prime) (hz : 2 ≤ z) (hN : N = z ^ k)
    (h2 : ¬ p ^ (e + 1) ∣ N) (h1 : p ^ e ∣ N) : k ∣ e := by
  have hN0 : N ≠ 0 := by rintro rfl; exact h2 (dvd_zero _)
  have he : N.factorization p = e := by
    have a := (hp.pow_dvd_iff_le_factorization hN0).1 h1
    have b : ¬ e + 1 ≤ N.factorization p := fun h => h2 ((hp.pow_dvd_iff_le_factorization hN0).2 h)
    omega
  rw [hN, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at he
  exact ⟨_, he.symm⟩

/-- A prime power that divides `M` sees the same residue in `c = N % M` as in `N`. -/
theorem mod_of_dvd {N M c q : ℕ} (hc : c = N % M) (hq : q ∣ M) : c % q = N % q := by
  rw [hc, Nat.mod_mod_of_dvd _ hq]

/-- One exact power: `p ^ (e + 1)` divides `M`, `p` is prime, `p ^ e` divides `c` and `p ^ (e + 1)` does not. -/
def valOk (M F c : ℕ) (v : ℕ × ℕ) : Bool :=
  primeTest F v.1 && M % v.1 ^ (v.2 + 1) == 0 && c % v.1 ^ v.2 == 0 && c % v.1 ^ (v.2 + 1) != 0

/-- One power residue: `l` is prime, divides `M`, `d ∣ l - 1`, `l ∤ c` and `c ^ ((l - 1) / d) ≢ 1` modulo `l`. -/
def resOk (M F c d : ℕ) (r : ℕ × ℕ) : Bool :=
  r.1 == d && primeTest F r.2 && M % r.2 == 0 && (r.2 - 1) % d == 0 && c % r.2 != 0 &&
    (c % r.2) ^ ((r.2 - 1) / d) % r.2 != 1

/-- The greatest common divisor of the exponents. -/
def gcdList (vs : List (ℕ × ℕ)) : ℕ := vs.foldr (fun v g => Nat.gcd v.2 g) 0

/-- A full certificate. -/
def certOk (M F c : ℕ) (vs rs : List (ℕ × ℕ)) : Bool :=
  vs.all (valOk M F c) && 0 < gcdList vs &&
    (List.range (gcdList vs + 1)).all (fun d => d < 2 || gcdList vs % d != 0 || rs.any (resOk M F c d))

/-- The short certificate: `p` is prime and divides `D(n)` exactly once. -/
def oneOk (M F c p : ℕ) : Bool :=
  primeTest F p && M % (p * p) == 0 && c % p == 0 && c % (p * p) != 0

theorem dvd_gcdList {k : ℕ} : ∀ vs : List (ℕ × ℕ), (∀ v ∈ vs, k ∣ v.2) → k ∣ gcdList vs
  | [], _ => dvd_zero k
  | v :: vs, h => by
    simp only [gcdList, List.foldr_cons]
    exact Nat.dvd_gcd (h v (by simp)) (dvd_gcdList vs fun w hw => h w (by simp [hw]))

theorem certOk_sound {M c N : ℕ} {vs rs : List (ℕ × ℕ)} (hc : c = N % M)
    (h : certOk M (Nat.factorial 316) c vs rs = true) : NotPower N := by
  intro z k hz hk hN
  simp only [certOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hv, hg⟩, hd⟩ := h
  have hkg : k ∣ gcdList vs := by
    refine dvd_gcdList vs fun v hv' => ?_
    have h' := hv v hv'
    simp only [valOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h'
    obtain ⟨⟨⟨hp, hM⟩, h1⟩, h2⟩ := h'
    have hM' : v.1 ^ (v.2 + 1) ∣ M := Nat.dvd_of_mod_eq_zero hM
    have hM'' : v.1 ^ v.2 ∣ M := (pow_dvd_pow _ (Nat.le_succ _)).trans hM'
    rw [mod_of_dvd hc hM''] at h1
    rw [mod_of_dvd hc hM'] at h2
    exact dvd_of_exact (prime_of_test hp) hz hN (fun h => h2 (Nat.mod_eq_zero_of_dvd h))
      (Nat.dvd_of_mod_eq_zero h1)
  have hkle : k ≤ gcdList vs := Nat.le_of_dvd hg hkg
  have hk' := hd k (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.any_eq_true] at hk'
  rcases hk' with (hk2 | hk2) | ⟨r, -, hr⟩
  · omega
  · exact hk2 (Nat.mod_eq_zero_of_dvd hkg)
  simp only [resOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hr
  obtain ⟨⟨⟨⟨⟨hr1, hl⟩, hM⟩, hl1⟩, hcl⟩, hpow⟩ := hr
  subst hr1
  have hlM : r.2 ∣ M := Nat.dvd_of_mod_eq_zero hM
  rw [mod_of_dvd hc hlM] at hcl hpow
  have hres := residue (prime_of_test hl) (Nat.dvd_of_mod_eq_zero hl1) hN
    (fun h => hcl (Nat.mod_eq_zero_of_dvd h))
  rw [← Nat.pow_mod] at hpow
  exact hpow ((show N ^ _ % r.2 = 1 % r.2 from hres).trans (Nat.mod_eq_of_lt (prime_of_test hl).one_lt))

theorem oneOk_sound {M c N p : ℕ} (hc : c = N % M) (h : oneOk M (Nat.factorial 316) c p = true) :
    NotPower N := by
  simp only [oneOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hp, hM⟩, h1⟩, h2⟩ := h
  intro z k hz hk hN
  have hM' : p ^ (1 + 1) ∣ M := by rw [pow_two]; exact Nat.dvd_of_mod_eq_zero hM
  have hM'' : p ^ 1 ∣ M := (pow_dvd_pow _ (by norm_num)).trans hM'
  rw [← pow_one p, mod_of_dvd hc hM''] at h1
  rw [← pow_two, mod_of_dvd hc hM'] at h2
  have := dvd_of_exact (e := 1) (prime_of_test hp) hz hN (fun h => h2 (Nat.mod_eq_zero_of_dvd h))
    (Nat.dvd_of_mod_eq_zero h1)
  have := Nat.le_of_dvd one_pos this
  omega

/-- The certificates of the `n` that need more than one prime. -/
abbrev Cert := List (ℕ × ℕ) × List (ℕ × ℕ)

/-- One step: `c` is the residue of the next `D`; `p` is the short certificate, or `0` to take the next long one. -/
def stepOk (M F c p : ℕ) (X : List Cert) : Option (List Cert) :=
  bif p == 0 then
    match X with
    | [] => none
    | x :: X' => bif certOk M F c x.1 x.2 then some X' else none
  else bif oneOk M F c p then some X else none

/-- `walk M F k m a b C X`, with `a, b` the residues of `D(m), D(m + 1)` modulo `M`, checks `D(m + 2), …, D(m + k + 1)`
with the short certificates packed in `C` (17 bits each) and the long ones in `X`, and returns the last two residues. -/
def walk (M F : ℕ) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → List Cert → Option (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → List Cert → Option (ℕ × ℕ))
    (fun _ a b _ _ => some (a, b))
    (fun _ ih m a b C X =>
      let c := (m + 1) * (a + b) % M
      match stepOk M F c (C % 131072) X with
      | none => none
      | some X' => ih (m + 1) b c (C / 131072) X')
    k

theorem walk_zero (M F m a b C : ℕ) (X : List Cert) : walk M F 0 m a b C X = some (a, b) := rfl

theorem walk_succ (M F k m a b C : ℕ) (X : List Cert) : walk M F (k + 1) m a b C X =
    match stepOk M F ((m + 1) * (a + b) % M) (C % 131072) X with
    | none => none
    | some X' => walk M F k (m + 1) b ((m + 1) * (a + b) % M) (C / 131072) X' := rfl

theorem stepOk_sound {M c N p : ℕ} {X X' : List Cert} (hc : c = N % M)
    (h : stepOk M (Nat.factorial 316) c p X = some X') : NotPower N := by
  unfold stepOk at h
  cases hp : (p == 0) <;> rw [hp] at h <;> simp only [Bool.cond_false, Bool.cond_true] at h
  · cases ho : oneOk M (Nat.factorial 316) c p <;> rw [ho] at h <;> simp at h
    exact oneOk_sound hc ho
  · rcases X with _ | ⟨x, X⟩
    · simp at h
    · simp only at h
      cases ho : certOk M (Nat.factorial 316) c x.1 x.2 <;> rw [ho] at h <;> simp at h
      exact certOk_sound hc ho

/-- What the walk proves. -/
theorem walk_sound' (M : ℕ) : ∀ (k m a b C : ℕ) (X : List Cert) (r : ℕ × ℕ),
    walk M (Nat.factorial 316) k m a b C X = some r →
    a = numDerangements m % M → b = numDerangements (m + 1) % M →
    (∀ j, m + 2 ≤ j → j ≤ m + k + 1 → NotPower (numDerangements j)) ∧
      r = (numDerangements (m + k) % M, numDerangements (m + k + 1) % M)
  | 0, m, a, b, C, X, r, h, ha, hb => by
    rw [walk_zero] at h
    cases h
    exact ⟨fun j h1 h2 => by omega, by simp [ha, hb]⟩
  | k + 1, m, a, b, C, X, r, h, ha, hb => by
    rw [walk_succ] at h
    have hc : (m + 1) * (a + b) % M = numDerangements (m + 2) % M := by
      rw [numDerangements_add_two, ha, hb]
      exact Nat.ModEq.mul_left _ (Nat.ModEq.add (Nat.mod_modEq _ M) (Nat.mod_modEq _ M))
    cases hs : stepOk M (Nat.factorial 316) ((m + 1) * (a + b) % M) (C % 131072) X with
    | none => rw [hs] at h; simp at h
    | some X' =>
      rw [hs] at h
      have hnp := stepOk_sound hc hs
      obtain ⟨h1, h2⟩ := walk_sound' M k (m + 1) b _ _ X' r h hb hc
      refine ⟨fun j hj1 hj2 => ?_, by rw [h2]; ring_nf⟩
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hj
      · exact hnp
      · exact h1 j (by omega) (by omega)

/-- The same, with the end of the block named. -/
theorem walk_sound (M k m a b C : ℕ) (X : List Cert) (a' b' m' : ℕ)
    (h : walk M (Nat.factorial 316) k m a b C X = some (a', b')) (hm : m + k = m')
    (ha : a = numDerangements m % M) (hb : b = numDerangements (m + 1) % M) :
    (∀ j, m + 2 ≤ j → j ≤ m' + 1 → NotPower (numDerangements j)) ∧
      a' = numDerangements m' % M ∧ b' = numDerangements (m' + 1) % M := by
  subst hm
  obtain ⟨h1, h2⟩ := walk_sound' M k m a b C X _ h ha hb
  exact ⟨h1, (Prod.mk.inj h2).1, (Prod.mk.inj h2).2⟩

end DerangementPowers
