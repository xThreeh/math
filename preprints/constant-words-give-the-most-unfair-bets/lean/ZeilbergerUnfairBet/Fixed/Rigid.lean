import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The step of the last `l` letters, away from the point 1

`step t` adds one random letter and multiplies by `t` at an occurrence of `A` and by `t⁻¹` at an occurrence of `B`.
If it has an eigenvalue of modulus 1 for some `t ≠ 1`, the occurrences of `A` and `B` alternate.
-/

open Finset

namespace LittFixed

variable {q l : ℕ}

/-- The last `l` letters after one more letter `c`. -/
def push (u : Fin l → Fin q) (c : Fin q) : Fin l → Fin q := fun i => if h : i.val + 1 < l then u ⟨i.val + 1, h⟩ else c

/-- `1` at `A` and `-1` at `B`. -/
def sc (A B v : Fin l → Fin q) : ℤ := (if v = A then 1 else 0) - (if v = B then 1 else 0)

theorem reach {P : (Fin l → Fin q) → Prop} {u : Fin l → Fin q} (h0 : P u) (h : ∀ u c, P u → P (push u c)) (v : Fin l → Fin q) :
    P v := by
  have key : ∀ k (hk : k ≤ l), P fun i => if h : i.val + k < l then u ⟨i.val + k, h⟩ else v ⟨i.val + k - l, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have h1 := h _ (v ⟨k, by omega⟩) (ih (by omega))
      convert h1 using 1
      funext i
      simp only [push]
      by_cases h2 : i.val + 1 < l
      · rw [dif_pos h2]
        by_cases h3 : i.val + (k + 1) < l
        · rw [dif_pos h3, dif_pos (by omega)]; congr 2; omega
        · rw [dif_neg h3, dif_neg (by omega)]; congr 2; omega
      · rw [dif_neg h2, dif_neg (by omega)]; congr 2; omega
  have := key l le_rfl
  convert this using 1
  funext i
  rw [dif_neg (by omega)]; congr 1; ext; simp

theorem exists_pred (hl : 0 < l) (v : Fin l → Fin q) : ∃ u c, push u c = v := by
  refine ⟨fun i => if h : i.val = 0 then v ⟨0, hl⟩ else v ⟨i.val - 1, by omega⟩, v ⟨l - 1, by omega⟩, ?_⟩
  funext i
  simp only [push]
  by_cases h : i.val + 1 < l
  · rw [dif_pos h, dif_neg (by simp)]; congr 1
  · rw [dif_neg h]; congr 1; ext; simp; omega

/-- A mean of numbers of modulus at most `‖w‖` is `w` only if all of them are `w`. -/
theorem mean_rigid {ι : Type*} [Fintype ι] {z : ι → ℂ} {w : ℂ} (h1 : ∀ i, ‖z i‖ ≤ ‖w‖)
    (h2 : ∑ i, z i = Fintype.card ι * w) (i : ι) : z i = w := by
  have h3 : ∀ j, ‖z j - w‖ ^ 2 ≤ 2 * (‖w‖ ^ 2 - (z j * (starRingEnd ℂ) w).re) := by
    intro j
    have := h1 j
    have h4 : ‖z j‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    linarith
  have h5 : ∑ j, 2 * (‖w‖ ^ 2 - (z j * (starRingEnd ℂ) w).re) = 0 := by
    rw [← mul_sum, sum_sub_distrib, ← Complex.re_sum, ← sum_mul, h2, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [← Complex.ofReal_pow]
  have h6 : ‖z i - w‖ ^ 2 ≤ 0 := by
    rw [← h5]
    exact (h3 i).trans (single_le_sum (f := fun j => 2 * (‖w‖ ^ 2 - (z j * (starRingEnd ℂ) w).re))
      (fun j _ => (sq_nonneg _).trans (h3 j)) (mem_univ i))
  have h7 : ‖z i - w‖ = 0 := by nlinarith [norm_nonneg (z i - w)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h7)

/-- The step. -/
noncomputable def stepL (A B : Fin l → Fin q) (t : ℂ) : ((Fin l → Fin q) → ℂ) →ₗ[ℂ] ((Fin l → Fin q) → ℂ) where
  toFun f u := (q : ℂ)⁻¹ * ∑ c, t ^ sc A B (push u c) * f (push u c)
  map_add' f g := by funext u; simp [mul_add, sum_add_distrib]
  map_smul' a f := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun c _ => by ring

variable {A B : Fin l → Fin q} {t : ℂ}

theorem rigid (hq : 0 < q) (hl : 0 < l) (hAB : A ≠ B) (hd : ∃ d : Fin q, (fun _ => d) ≠ A ∧ (fun _ => d) ≠ B)
    (ht : ‖t‖ = 1) (ht1 : t ≠ 1) {lam : ℂ} (hlam : ‖lam‖ = 1) {f : (Fin l → Fin q) → ℂ} (hf : f ≠ 0)
    (he : stepL A B t f = lam • f) :
    ∃ φ : (Fin l → Fin q) → ℤ, (∀ v, φ v = 0 ∨ φ v = 1) ∧ ∀ u c, sc A B (push u c) = φ (push u c) - φ u := by
  have ht0 : t ≠ 0 := norm_pos_iff.1 (by rw [ht]; exact one_pos)
  have : Nonempty (Fin l → Fin q) := ⟨A⟩
  obtain ⟨u0, hu0⟩ := Finite.exists_max fun u => ‖f u‖
  have hpos : 0 < ‖f u0‖ := by
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hf
    exact (norm_pos_iff.2 hv).trans_le (hu0 v)
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hstep : ∀ u, ‖f u‖ = ‖f u0‖ → ∀ c, t ^ sc A B (push u c) * f (push u c) = lam * f u := by
    intro u hu
    refine mean_rigid (fun c => ?_) ?_
    · rw [norm_mul, norm_zpow, ht, one_zpow, one_mul, norm_mul, hlam, one_mul, hu]; exact hu0 _
    · have := congrFun he u
      simp only [stepL, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul] at this
      rw [Fintype.card_fin, ← this, mul_inv_cancel_left₀ hq0]
  have hall : ∀ v, ‖f v‖ = ‖f u0‖ := reach (P := fun v => ‖f v‖ = ‖f u0‖) rfl fun u c hu => by
    have := congrArg norm (hstep u hu c)
    rwa [norm_mul, norm_zpow, ht, one_zpow, one_mul, norm_mul, hlam, one_mul, hu] at this
  have h0 : ∀ v, f v ≠ 0 := fun v => norm_pos_iff.1 (by rw [hall]; exact hpos)
  have hlam1 : lam = 1 := by
    obtain ⟨d, h1, h2⟩ := hd
    have h3 : push (fun _ : Fin l => d) d = fun _ => d := by funext i; simp [push]
    have h4 := hstep (fun _ => d) (hall _) d
    rw [h3, show sc A B (fun _ => d) = 0 by simp [sc, h1, h2], zpow_zero] at h4
    exact (mul_right_cancel₀ (h0 _) h4).symm
  have hs : ∀ u c, t ^ sc A B (push u c) * f (push u c) = f u := fun u c => by
    rw [hstep u (hall u) c, hlam1, one_mul]
  have hA : ∀ u c, push u c = A → f u = t * f A := fun u c h => by
    have := hs u c
    rw [h, show sc A B A = 1 by simp [sc, hAB], zpow_one] at this; exact this.symm
  have hB : ∀ u c, push u c = B → f B = t * f u := fun u c h => by
    have := hs u c
    rw [h, show sc A B B = -1 by simp [sc, hAB.symm], zpow_neg_one] at this
    rw [← this, mul_inv_cancel_left₀ ht0]
  have hO : ∀ u c, push u c ≠ A → push u c ≠ B → f (push u c) = f u := fun u c h1 h2 => by
    have := hs u c
    rwa [show sc A B (push u c) = 0 by simp [sc, h1, h2], zpow_zero, one_mul] at this
  have hne : t * f A ≠ f A := fun h => ht1 (mul_right_cancel₀ (h0 A) (h.trans (one_mul _).symm))
  have hb : f B = t * f A := by
    by_contra hb
    have h1 : ∀ v, f v = f A := reach (P := fun v => f v = f A) rfl fun u c hu => by
      by_cases h2 : push u c = A
      · rw [h2]
      by_cases h3 : push u c = B
      · exact absurd (by rw [← hu]; exact hB u c h3) hb
      · rw [hO u c h2 h3, hu]
    obtain ⟨u, c, h2⟩ := exists_pred hl A
    exact hne (by rw [← hA u c h2]; exact h1 u)
  classical
  refine ⟨fun v => if f v = f A then 1 else 0, fun v => by by_cases h : f v = f A <;> simp [h], fun u c => ?_⟩
  by_cases h2 : push u c = A
  · have h3 : f u ≠ f A := by rw [hA u c h2]; exact hne
    simp [h2, h3, sc, hAB]
  by_cases h3 : push u c = B
  · have h4 : f u = f A := mul_left_cancel₀ ht0 (by rw [← hB u c h3, hb])
    have h5 : f B ≠ f A := by rw [hb]; exact hne
    simp [h3, h4, h5, sc, hAB.symm]
  · simp [sc, h2, h3, hO u c h2 h3]

end LittFixed
