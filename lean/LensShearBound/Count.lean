import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Two counting tools

* `card_zeros_le`: zeros of a function of one real variable, from the zeros of its derivative and
  the points where it may fail to be differentiable.
* `cuspPoly`: a nonzero polynomial of degree at most 24.
-/

open Set Polynomial ComplexConjugate

namespace LensShearBound

theorem card_zeros_le {h h' : ℝ → ℝ} {a b : ℝ} {B D Z : Finset ℝ}
    (hd : ∀ x ∈ Ioo a b, x ∉ B → HasDerivAt h (h' x) x)
    (hD : ∀ x ∈ Ioo a b, x ∉ B → h' x = 0 → x ∈ D)
    (hZ : ∀ x ∈ Z, x ∈ Ioo a b ∧ x ∉ B ∧ h x = 0) : Z.card ≤ D.card + B.card + 1 := by
  classical
  refine (Finset.card_le_of_interleaved (t := D ∪ B) fun x hx y hy hxy _ => ?_).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) 1)
  by_cases hB : ∃ z ∈ B, x < z ∧ z < y
  · obtain ⟨z, hz, h1⟩ := hB
    exact ⟨z, Finset.mem_union_right _ hz, h1⟩
  push Not at hB
  obtain ⟨hxI, hxB, hx0⟩ := hZ x hx
  obtain ⟨hyI, hyB, hy0⟩ := hZ y hy
  have hI : ∀ t ∈ Icc x y, t ∈ Ioo a b ∧ t ∉ B := by
    intro t ht
    refine ⟨⟨hxI.1.trans_le ht.1, ht.2.trans_lt hyI.2⟩, fun htB => ?_⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · exact hxB (h1 ▸ htB)
    · exact hyB (le_antisymm ht.2 (hB t htB h1) ▸ htB)
  obtain ⟨t, ht, ht0⟩ := exists_hasDerivAt_eq_zero (f := h) (f' := h') hxy
    (fun t ht => (hd t (hI t ht).1 (hI t ht).2).continuousAt.continuousWithinAt)
    (hx0.trans hy0.symm)
    (fun t ht => hd t (hI t (Ioo_subset_Icc_self ht)).1 (hI t (Ioo_subset_Icc_self ht)).2)
  have h2 := hI t (Ioo_subset_Icc_self ht)
  exact ⟨t, Finset.mem_union_left _ (hD t h2.1 h2.2 ht0), ht⟩

/-- A nonzero polynomial has few zeros on the unit circle, counted by angle. -/
theorem exists_angles {P : ℂ[X]} (hP : P ≠ 0) (b : ℝ) : ∃ D : Finset ℝ, D.card ≤ P.natDegree ∧
    ∀ θ ∈ Ioo b (b + 2 * Real.pi), P.eval (Complex.exp (θ * Complex.I)) = 0 → θ ∈ D := by
  classical
  set T : Set ℝ := {θ | θ ∈ Ioo b (b + 2 * Real.pi) ∧ P.eval (Complex.exp (θ * Complex.I)) = 0}
  have hinj : InjOn (fun θ : ℝ => Complex.exp (θ * Complex.I)) T := by
    intro x hx y hy hxy
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hxy
    have h1 : x = y + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    have h2 := hx.1.1; have h3 := hx.1.2; have h4 := hy.1.1; have h5 := hy.1.2
    have hpi := Real.pi_pos
    have h6 : (n : ℝ) < 1 := by nlinarith
    have h7 : (-1 : ℝ) < n := by nlinarith
    have h8 : n = 0 := by
      have a1 : n < 1 := by exact_mod_cast h6
      have a2 : -1 < n := by exact_mod_cast h7
      omega
    simpa [h8] using h1
  have hmap : MapsTo (fun θ : ℝ => Complex.exp (θ * Complex.I)) T (P.roots.toFinset : Set ℂ) := by
    intro x hx
    simpa [hP] using hx.2
  have hfin : T.Finite := Set.Finite.of_injOn hmap hinj (Finset.finite_toSet _)
  refine ⟨hfin.toFinset, ?_, fun θ h1 h2 => by simpa using ⟨h1, h2⟩⟩
  refine le_trans (Finset.card_le_card_of_injOn
    (fun θ : ℝ => Complex.exp (θ * Complex.I)) (t := P.roots.toFinset) ?_ ?_)
    ((Multiset.toFinset_card_le _).trans (card_roots' P))
  · intro x hx; exact hmap (by simpa using hx)
  · intro x hx y hy; exact hinj (by simpa using hx) (by simpa using hy)

/-- `k² + 4 (w - β)²`. -/
noncomputable def polyA (k : ℝ) (β : ℂ) : ℂ[X] := C ((k : ℂ) ^ 2) + 4 * (X - C β) ^ 2

/-- `k² w² + 4 (1 - conj β w)²`. -/
noncomputable def polyC (k : ℝ) (β : ℂ) : ℂ[X] :=
  C ((k : ℂ) ^ 2) * X ^ 2 + 4 * (1 - C (conj β) * X) ^ 2

/-- The polynomial that vanishes at the cusp directions. -/
noncomputable def cuspPoly (k : ℝ) (β : ℂ) : ℂ[X] :=
  (C ((k : ℂ) ^ 2) * (polyC k β * X ^ 4 - polyA k β) ^ 2 - polyA k β ^ 3
    - polyC k β ^ 3 * X ^ 6) ^ 2 - 4 * polyA k β ^ 3 * polyC k β ^ 3 * X ^ 6

theorem natDegree_cuspPoly_le (k : ℝ) (β : ℂ) : (cuspPoly k β).natDegree ≤ 24 := by
  have hA : (polyA k β).natDegree ≤ 2 := by unfold polyA; compute_degree
  have hC : (polyC k β).natDegree ≤ 2 := by unfold polyC; compute_degree
  unfold cuspPoly
  generalize polyA k β = A at *
  generalize polyC k β = E at *
  have h1 : (E * X ^ 4 - A).natDegree ≤ 6 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]; omega
  have h2 : (C ((k : ℂ) ^ 2) * (E * X ^ 4 - A) ^ 2).natDegree ≤ 12 :=
    (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))
  have h3 : (A ^ 3).natDegree ≤ 6 := natDegree_pow_le.trans (by omega)
  have h4 : (E ^ 3 * X ^ 6).natDegree ≤ 12 := by
    refine natDegree_mul_le.trans ?_
    have : (E ^ 3).natDegree ≤ 6 := natDegree_pow_le.trans (by omega)
    rw [natDegree_X_pow]; omega
  have h5 : (4 * A ^ 3).natDegree ≤ 6 := by
    refine natDegree_mul_le.trans ?_
    have : (4 : ℂ[X]).natDegree = 0 := natDegree_ofNat 4
    omega
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_pow_le.trans ?_
    have := (natDegree_sub_le (C ((k : ℂ) ^ 2) * (E * X ^ 4 - A) ^ 2 - A ^ 3) (E ^ 3 * X ^ 6))
    have := (natDegree_sub_le (C ((k : ℂ) ^ 2) * (E * X ^ 4 - A) ^ 2) (A ^ 3))
    omega
  · rw [mul_assoc]
    refine natDegree_mul_le.trans ?_
    omega

theorem cuspPoly_ne_zero {k : ℝ} (hk : 0 < k) (β : ℂ) : cuspPoly k β ≠ 0 := by
  intro h
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have key : ∀ Q : ℂ[X], cuspPoly k β = X ^ 4 * Q → Q.eval 0 = 0 := by
    intro Q hQ
    rw [h, eq_comm, mul_eq_zero] at hQ
    rcases hQ with hQ | hQ
    · exact absurd hQ (pow_ne_zero _ X_ne_zero)
    · simp [hQ]
  have h0 : 16 * β ^ 4 * ((k : ℂ) ^ 2 + 4 * β ^ 2) ^ 4 = 0 := by
    have := congrArg (eval 0) h
    simp only [cuspPoly, polyA, polyC, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      eval_ofNat, eval_one, eval_zero] at this
    linear_combination this
  rcases mul_eq_zero.1 h0 with h1 | h1
  · have hβ : β = 0 := by simpa using h1
    subst hβ
    have := key ((-4 * polyA k 0 ^ 2 + C ((k : ℂ) ^ 2) * (polyC k 0 ^ 2 * X ^ 6
      - 2 * polyA k 0 * polyC k 0 * X ^ 2) - polyC k 0 ^ 3 * X ^ 4) ^ 2
      - 4 * polyA k 0 ^ 3 * polyC k 0 ^ 3 * X ^ 2) (by
        simp only [cuspPoly, polyA, polyC, map_zero]; ring)
    simp [polyA, polyC, hk'] at this
  · have hb : (k : ℂ) ^ 2 + 4 * β ^ 2 = 0 := by simpa using h1
    have hA : polyA k β = 4 * X * (X - 2 * C β) := by
      have : C ((k : ℂ) ^ 2) = -4 * C β ^ 2 := by
        have h4 : (4 : ℂ[X]) = C 4 := rfl
        rw [eq_neg_of_add_eq_zero_left hb, h4]; simp
      rw [polyA, this]; ring
    have := key ((16 * (X - 2 * C β) ^ 2 * (C ((k : ℂ) ^ 2) - polyA k β)
      + C ((k : ℂ) ^ 2) * (polyC k β ^ 2 * X ^ 6
      - 2 * polyA k β * polyC k β * X ^ 2) - polyC k β ^ 3 * X ^ 4) ^ 2
      - 4 * polyA k β ^ 3 * polyC k β ^ 3 * X ^ 2) (by
        simp only [cuspPoly, hA]; ring)
    have hβ : β ≠ 0 := by
      rintro rfl
      simp [hk'] at hb
    rw [hA] at this
    simp only [polyC, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      eval_ofNat, eval_one] at this
    have h2 : 256 * (k : ℂ) ^ 4 * β ^ 4 = 0 := by linear_combination this / 16
    simp [hk', hβ] at h2

/-- The algebra behind the cusp polynomial. -/
theorem eval_cuspPoly {k : ℝ} (hk : 0 < k) {β w s c : ℂ} (hw : w * conj w = 1)
    (hs : s ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) (hq : k * c = (w - β) * s ^ 2)
    (h : w ^ 3 * conj (-k * (1 + c ^ 2) / s ^ 3) = -k * (1 + c ^ 2) / s ^ 3) :
    (cuspPoly k β).eval w = 0 := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = k * (1 + c ^ 2) / s ^ 2 := ⟨_, rfl⟩
  have hqq : w - β = k * c / s ^ 2 := by field_simp; linear_combination -hq
  have hA : (k : ℂ) ^ 2 + 4 * (w - β) ^ 2 = r ^ 2 := by
    rw [hqq, hr]; field_simp
    have : s ^ 2 = 1 - c ^ 2 := by linear_combination hsc
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, this]; ring
  have hG : (-k * (1 + c ^ 2) / s ^ 3) ^ 2 = r ^ 2 * (k + r) / (2 * k) := by
    rw [hr]; field_simp
    have : s ^ 2 = 1 - c ^ 2 := by linear_combination hsc
    rw [this]; ring
  have hAc : (k : ℂ) ^ 2 + 4 * (conj w - conj β) ^ 2 = conj r ^ 2 := by
    have := congrArg conj hA
    simpa only [map_add, map_mul, map_pow, map_sub, Complex.conj_ofReal, map_ofNat] using this
  have hC : (k : ℂ) ^ 2 * w ^ 2 + 4 * (1 - conj β * w) ^ 2 = w ^ 2 * conj r ^ 2 := by
    rw [← hAc]
    linear_combination (-4 * (1 + w * conj w - 2 * w * conj β)) * hw
  have hE : r ^ 2 * (k + r) = w ^ 6 * (conj r ^ 2 * (k + conj r)) := by
    have h2 := congrArg (· ^ 2) h
    simp only [mul_pow, ← map_pow, hG] at h2
    simp only [map_div₀, map_mul, map_pow, map_add, Complex.conj_ofReal, map_ofNat] at h2
    field_simp at h2
    linear_combination -h2
  simp only [cuspPoly, polyA, polyC, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      eval_ofNat, eval_one]
  rw [hA, hC]
  have h1 : (k : ℂ) * (w ^ 6 * conj r ^ 2 - r ^ 2) = r ^ 3 - w ^ 6 * conj r ^ 3 := by
    linear_combination -hE
  have h2 : (k : ℂ) ^ 2 * (w ^ 2 * conj r ^ 2 * w ^ 4 - r ^ 2) ^ 2
      = (r ^ 3 - w ^ 6 * conj r ^ 3) ^ 2 := by rw [← h1]; ring
  rw [h2]; ring

end LensShearBound
