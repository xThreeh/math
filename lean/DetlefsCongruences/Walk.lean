import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import DetlefsCongruences.Sieve
import DetlefsCongruences.Program

/-! # The three functions modulo a prime power, without inverses

A number `Y` is kept as `p ^ e * w` with `p ∤ w`, and two residues `U` and `V` modulo `q` with `w * V ≡ U`. A step
multiplies `Y` by `a / b`: the factors `p` of `a` and `b` go to `e`, and the rest of `a` and `b` multiply `U` and `V`.
This file proves that `chooseGo` and `franelGo` of `Program.lean` keep this invariant, and what `differs` then shows.
-/

namespace DetlefsCongruences

open Finset

theorem strip_spec {p : ℕ} (hp : 2 ≤ p) : ∀ a, 0 < a → a = p ^ (strip p a).1 * (strip p a).2 ∧ ¬ p ∣ (strip p a).2 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha
    rw [strip]
    split_ifs with h
    · have hd : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha (Nat.dvd_of_mod_eq_zero h.2.2)) (by omega)
      obtain ⟨h1, h2⟩ := ih (a / p) (Nat.div_lt_self ha (by omega)) hd
      generalize (strip p (a / p)).1 = x at h1 ⊢
      generalize (strip p (a / p)).2 = y at h1 h2 ⊢
      refine ⟨?_, h2⟩
      calc a = p * (a / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2.2)).symm
        _ = _ := by rw [h1, pow_succ]; ring
    · refine ⟨by simp, fun hd => h ⟨hp, ha, Nat.mod_eq_zero_of_dvd hd⟩⟩

theorem powMod_cast (m : ℕ) : ∀ e b acc, (powMod m b e acc : ZMod m) = acc * b ^ e := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro b acc
    rw [powMod]
    split_ifs with h h2
    · subst h; simp
    · rw [ih (e / 2) (by omega)]
      have he : (b : ZMod m) ^ e = ((b : ZMod m) * b) ^ (e / 2) * b := by
        rw [← sq, ← pow_mul, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]
      simp only [ZMod.natCast_mod, Nat.cast_mul, he]; ring
    · rw [ih (e / 2) (by omega)]
      have he : (b : ZMod m) ^ e = ((b : ZMod m) * b) ^ (e / 2) := by
        rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
      simp only [ZMod.natCast_mod, Nat.cast_mul, he]

theorem val_pow_mul {p i x : ℕ} (hp : p.Prime) (hx : ¬ p ∣ x) : (p ^ i * x).factorization p = i := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (dvd_zero p)
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hx0, Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hx]
  simp

theorem pow_mul_eq {p i j x y : ℕ} (hp : p.Prime) (hx : ¬ p ∣ x) (hy : ¬ p ∣ y) (h : p ^ i * x = p ^ j * y) :
    i = j ∧ x = y := by
  have hij : i = j := by rw [← val_pow_mul (i := i) hp hx, ← val_pow_mul (i := j) hp hy, h]
  subst hij
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) h⟩

/-- `Y = p ^ e * w` with `p ∤ w` and `w * V ≡ U` modulo `q`. -/
def Rep (p q Y e U V : ℕ) : Prop := ∃ w, Y = p ^ e * w ∧ ¬ p ∣ w ∧ ((w * V : ℕ) : ZMod q) = U

/-- One step: `X * b = Y * a`. -/
theorem Rep.step {p q X Y a b e U V : ℕ} (hp : p.Prime) (hY : Rep p q Y e U V) (ha : 0 < a) (hb : 0 < b)
    (h : X * b = Y * a) :
    Rep p q X (e + (strip p a).1 - (strip p b).1) (U * (strip p a).2 % q) (V * (strip p b).2 % q) := by
  obtain ⟨w, rfl, hw, hu⟩ := hY
  obtain ⟨ea, hs⟩ := strip_spec hp.two_le a ha
  obtain ⟨eb, ht⟩ := strip_spec hp.two_le b hb
  set α := (strip p a).1; set s := (strip p a).2; set β := (strip p b).1; set t := (strip p b).2
  have hw0 : w ≠ 0 := by rintro rfl; exact hw (dvd_zero p)
  have hX0 : X ≠ 0 := by
    rintro rfl
    rw [zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at h
    rcases h with (h | h) | h
    · exact pow_ne_zero _ hp.ne_zero h
    · exact hw0 h
    · omega
  obtain ⟨v, w', hw', hX⟩ := Nat.exists_eq_pow_mul_and_not_dvd hX0 p hp.ne_one
  have hE : p ^ (v + β) * (w' * t) = p ^ (e + α) * (w * s) := by
    rw [hX, eb] at h; rw [ea] at h
    rw [pow_add, pow_add]
    calc p ^ v * p ^ β * (w' * t) = p ^ v * w' * (p ^ β * t) := by ring
      _ = p ^ e * w * (p ^ α * s) := h
      _ = _ := by ring
  have hpw : ¬ p ∣ w' * t := fun d => ((Nat.Prime.dvd_mul hp).1 d).elim hw' ht
  have hps : ¬ p ∣ w * s := fun d => ((Nat.Prime.dvd_mul hp).1 d).elim hw hs
  obtain ⟨h1, h2⟩ := pow_mul_eq hp hpw hps hE
  refine ⟨w', by rw [hX, show v = e + α - β by omega], hw', ?_⟩
  have e2 : ((w' : ℕ) : ZMod q) * t = w * s := by exact_mod_cast congrArg (fun x : ℕ => (x : ZMod q)) h2
  simp only [ZMod.natCast_mod, Nat.cast_mul] at hu ⊢
  rw [← hu]
  linear_combination (V : ZMod q) * e2

theorem Rep.one (p q : ℕ) (hp : 2 ≤ p) : Rep p q 1 0 (1 % q) (1 % q) :=
  ⟨1, by simp, fun h => by have := Nat.le_of_dvd one_pos h; omega, by simp⟩

theorem chooseGo_spec {p q A N : ℕ} (hp : p.Prime) : ∀ i e U V, i ≤ N → Rep p q ((A + i).choose i) e U V →
    Rep p q ((A + N).choose N) (chooseGo p q A N i e U V).1 (chooseGo p q A N i e U V).2.1
      (chooseGo p q A N i e U V).2.2 := by
  intro i
  induction h : N - i using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    intro e U V hi hr
    rw [chooseGo]
    split_ifs with hlt
    · refine ih (N - (i + 1)) (by omega) (i + 1) rfl _ _ _ (by omega) ?_
      refine Rep.step hp hr (by omega) (by omega) ?_
      have := Nat.add_one_mul_choose_eq (A + i) i
      rw [show A + (i + 1) = A + i + 1 by ring]
      linarith
    · obtain rfl : i = N := by omega
      exact hr

/-- If `C(A + N, N) ≡ c` modulo `q`, the two sides that `differs` compares are equal. -/
theorem chooseGo_eq {p q A N c : ℕ} (hp : p.Prime) (h : (A + N).choose N ≡ c [MOD q]) :
    powMod q p (chooseGo p q A N 0 0 (1 % q) (1 % q)).1 1 * (chooseGo p q A N 0 0 (1 % q) (1 % q)).2.1 % q =
      c * (chooseGo p q A N 0 0 (1 % q) (1 % q)).2.2 % q := by
  have hr := chooseGo_spec (A := A) (N := N) hp 0 0 (1 % q) (1 % q) (Nat.zero_le _) (by simpa using Rep.one p q hp.two_le)
  generalize chooseGo p q A N 0 0 (1 % q) (1 % q) = r at hr ⊢
  obtain ⟨e, U, V⟩ := r
  obtain ⟨w, hY, -, hu⟩ := hr
  have hc : (((A + N).choose N : ℕ) : ZMod q) = c := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  rw [← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_mul, powMod_cast] at hu ⊢
  rw [← hu, ← hc, hY]
  push_cast; ring

/-- The state of `franelGo` after `k` steps. -/
def FRep (p q n k e N D S : ℕ) : Prop :=
  Rep p q (n.choose k) e N D ∧ (S : ZMod q) = (D : ZMod q) ^ 3 * ∑ i ∈ range (k + 1), ((n.choose i : ℕ) : ZMod q) ^ 3

theorem franelGo_spec {p q n : ℕ} (hp : p.Prime) : ∀ k e N D S, k ≤ n → FRep p q n k e N D S →
    ((franelGo p q n k e N D S).1 : ZMod q) = ((franelGo p q n k e N D S).2 : ZMod q) ^ 3 * (franel n : ZMod q) := by
  intro k
  induction h : n - k using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    intro e N D S hk ⟨hr, hs⟩
    rw [franelGo]
    split_ifs with hlt
    · have hr' := Rep.step (X := n.choose (k + 1)) hp hr (a := n - k) (b := k + 1) (by omega) (by omega)
        (Nat.choose_succ_right_eq n k)
      refine ih (n - (k + 1)) (by omega) (k + 1) rfl _ _ _ _ (by omega) ⟨hr', ?_⟩
      obtain ⟨w', hC, -, hw'⟩ := hr'
      set s := (strip p (n - k)).2
      set t := (strip p (k + 1)).2
      set e' := e + (strip p (n - k)).1 - (strip p (k + 1)).1
      rw [sum_range_succ (n := k + 1), hC]
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, powMod_cast] at hw' hs ⊢
      rw [hs]
      linear_combination (-((p : ZMod q) ^ (3 * e')) * (((N : ZMod q) * s) ^ 2 + (N : ZMod q) * s * (w' * (D * t)) +
        ((w' : ZMod q) * (D * t)) ^ 2)) * hw'
    · obtain rfl : k = n := by omega
      rw [hs, franel]; push_cast; rfl

/-- If `f(n) ≡ 2` modulo `q`, the two sides that `differs` compares are equal. -/
theorem franelGo_eq {p q n : ℕ} (hp : p.Prime) (h : franel n ≡ 2 [MOD q]) :
    (franelGo p q n 0 0 (1 % q) (1 % q) (1 % q)).1 % q =
      2 * ((franelGo p q n 0 0 (1 % q) (1 % q) (1 % q)).2 * (franelGo p q n 0 0 (1 % q) (1 % q) (1 % q)).2 % q *
        (franelGo p q n 0 0 (1 % q) (1 % q) (1 % q)).2) % q := by
  have hr := franelGo_spec (n := n) (q := q) hp 0 0 (1 % q) (1 % q) (1 % q) (Nat.zero_le _)
    ⟨by simpa using Rep.one p q hp.two_le, by simp⟩
  generalize franelGo p q n 0 0 (1 % q) (1 % q) (1 % q) = r at hr ⊢
  have hc : ((franel n : ℕ) : ZMod q) = 2 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  rw [← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_mul, ZMod.natCast_mod, hr, hc]
  push_cast; ring

theorem differs_two {p j n : ℕ} (hp : p.Prime) (h : differs 2 p j n = true) : ¬ franel n ≡ 2 [MOD p ^ j] := by
  intro hf
  simp only [differs, Nat.pow_eq, ↓reduceIte, bne_iff_ne, ne_eq] at h
  exact h (franelGo_eq hp hf)

theorem differs_choose {p j n k : ℕ} (hp : p.Prime) (hk : k ≠ 2) (h : differs k p j n = true) :
    ¬ ((k - 1) * n + n).choose n ≡ k [MOD p ^ j] := by
  intro hf
  simp only [differs, Nat.pow_eq, hk, ↓reduceIte, bne_iff_ne, ne_eq] at h
  exact h (chooseGo_eq hp hf)

end DetlefsCongruences
