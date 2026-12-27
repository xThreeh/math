import RightTriangles.Count
import RightTriangles.Main
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The coefficients of the quadratic polynomial

`D k` is the number of oblique right triangles in a strip of height `k`, up to horizontal
translation, and `E k` is the sum of their extents. They give the coefficients of the polynomial,
and both have a formula with divisors.
-/

open Finset

namespace RightTriangles

/-- A right triangle is oblique if none of its legs is parallel to an axis. -/
def IsOblique (s : Finset (ℤ × ℤ)) : Prop :=
  ∃ P A B : ℤ × ℤ, s = {P, A, B} ∧
    (A.1 - P.1) * (B.1 - P.1) + (A.2 - P.2) * (B.2 - P.2) = 0 ∧
    (A.1 ≠ P.1 ∧ A.2 ≠ P.2) ∧ B.1 ≠ P.1 ∧ B.2 ≠ P.2

/-- The oblique right triangles with vertices in the rows `0, ..., k`, one for each class up to
horizontal translation: the one whose leftmost vertex has abscissa `0`. -/
def obliques (k : ℕ) : Set (Finset (ℤ × ℤ)) :=
  {s | IsOblique s ∧ (∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ k) ∧ ∃ p ∈ s, p.1 = 0}

/-- The largest abscissa, which is the extent of a triangle whose smallest abscissa is `0`. -/
def extent (s : Finset (ℤ × ℤ)) : ℕ := s.sup fun p => p.1.toNat

/-- The number of oblique right triangles up to horizontal translation. -/
noncomputable def D (k : ℕ) : ℕ := (obliques k).ncard

/-- The sum of their extents. -/
noncomputable def E (k : ℕ) : ℕ := ∑ᶠ s ∈ obliques k, extent s

/-! ### The triangles as sets and as ordered triples -/

def verts (t : Triple) : Finset (ℤ × ℤ) := {t.1, t.2.1, t.2.2}

theorem verts_inj (k : ℕ) : Set.InjOn verts (reps k : Set Triple) := fun _ hs _ ht h =>
  good_inj (mem_reps.1 hs).2.1 (mem_reps.1 ht).2.1 h

theorem extent_verts {k : ℕ} {t : Triple} (_h : t ∈ reps k) : extent (verts t) = (hi t).toNat := by
  simp only [extent, verts, sup_insert, sup_singleton, hi]
  omega

theorem verts_mem {k : ℕ} {t : Triple} (h : t ∈ reps k) : verts t ∈ obliques k := by
  have hh := heights h
  obtain ⟨r, g, s, l⟩ := mem_reps.1 h
  refine ⟨⟨t.1, t.2.1, t.2.2, rfl, g.1, ⟨s.1, hh.1⟩, s.2, hh.2⟩, ?_, ?_⟩
  · intro p hp
    simp only [verts, mem_insert, mem_singleton] at hp
    simp only [Rows, lo] at r l
    rcases hp with rfl | rfl | rfl <;> omega
  · simp only [verts, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
    simp only [lo] at l; omega

theorem rep_of {k : ℕ} {P A B : ℤ × ℤ}
    (h : (A.1 - P.1) * (B.1 - P.1) + (A.2 - P.2) * (B.2 - P.2) = 0)
    (g : 0 < (A.1 - P.1) * (B.2 - P.2) - (A.2 - P.2) * (B.1 - P.1))
    (hA : A.1 ≠ P.1) (hB : B.1 ≠ P.1)
    (hs : ∀ p ∈ ({P, A, B} : Finset (ℤ × ℤ)), 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ k)
    (h0 : ∃ p ∈ ({P, A, B} : Finset (ℤ × ℤ)), p.1 = 0) : (P, A, B) ∈ reps k := by
  have hP := hs P (by simp)
  have hA' := hs A (by simp)
  have hB' := hs B (by simp)
  refine mem_reps.2 ⟨⟨hP.2, hA'.2, hB'.2⟩, ⟨h, g⟩, ⟨hA, hB⟩, ?_⟩
  simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left] at h0
  simp only [lo]; omega

theorem image_verts (k : ℕ) : verts '' (reps k : Set Triple) = obliques k := by
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩; exact verts_mem ht
  · rintro ⟨⟨P, A, B, rfl, h, ⟨a1, a2⟩, b1, b2⟩, hs, h0⟩
    have hne : (A.1 - P.1) * (B.2 - P.2) - (A.2 - P.2) * (B.1 - P.1) ≠ 0 := by
      intro e
      have : (A.1 - P.1) * ((B.1 - P.1) ^ 2 + (B.2 - P.2) ^ 2) = 0 := by
        linear_combination (B.1 - P.1) * h + (B.2 - P.2) * e
      have p : 0 < (B.1 - P.1) ^ 2 + (B.2 - P.2) ^ 2 := by
        have := sub_ne_zero.2 b1; positivity
      exact (mul_ne_zero (sub_ne_zero.2 a1) p.ne') this
    rcases lt_or_gt_of_ne hne with g | g
    · have c : ({P, A, B} : Finset (ℤ × ℤ)) = {P, B, A} := by rw [pair_comm A B]
      rw [c] at hs h0 ⊢
      exact ⟨(P, B, A), rep_of (by linarith) (by linarith) b1 a1 hs h0, rfl⟩
    · exact ⟨(P, A, B), rep_of h g a1 b1 hs h0, rfl⟩

theorem sum_obliques (k : ℕ) (F : ℕ → ℕ) :
    ∑ᶠ s ∈ obliques k, F (extent s) = ∑ t ∈ reps k, F (hi t).toNat := by
  rw [← image_verts, finsum_mem_image (verts_inj k), finsum_mem_coe_finset]
  exact sum_congr rfl fun t ht => by rw [extent_verts ht]

theorem D_card (k : ℕ) : D k = #(reps k) := by
  rw [D, ← image_verts, (verts_inj k).ncard_image, Set.ncard_coe_finset]

theorem E_sum (k : ℕ) : E k = ∑ t ∈ reps k, (hi t).toNat := sum_obliques k id

/-! ### The theorems -/

/-- The extent of an oblique right triangle in a strip of height `k` is at most `k² + 1`. -/
theorem extent_le (k : ℕ) : ∀ s ∈ obliques k, extent s ≤ k ^ 2 + 1 := by
  rw [← image_verts]
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨r, g, s, l⟩ := mem_reps.1 ht
  have := extent_triple r g s
  rw [extent_verts ht, sq]
  rw [l] at this
  have e : ((k * k + 1 : ℕ) : ℤ) = (k : ℤ) * k + 1 := by push_cast; ring
  omega

theorem card_last (k : ℕ) (hk : 2 ≤ k) : #{t ∈ reps k | hi t = (k : ℤ) * k + 1} = 4 := by
  rw [← full_sdiff, ← card_four (k := k) (by exact_mod_cast hk)]
  congr 1; ext t
  rw [not_axis k hk le_rfl]; simp

/-- Exactly four of them have this extent. -/
theorem four_of_largest_extent (k : ℕ) (hk : 2 ≤ k) :
    {s ∈ obliques k | extent s = k ^ 2 + 1}.ncard = 4 := by
  rw [← card_last k hk, ← Set.ncard_coe_finset,
    ← ((verts_inj k).mono (coe_subset.2 (filter_subset _ _))).ncard_image]
  congr 1; ext s
  have e : ((k ^ 2 + 1 : ℕ) : ℤ) = (k : ℤ) * k + 1 := by push_cast; ring
  simp only [← image_verts, Set.mem_ofPred_eq, Set.mem_image, mem_coe, mem_filter]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    rw [extent_verts ht] at h
    have := hi_pos ht
    exact ⟨t, ⟨ht, by omega⟩, rfl⟩
  · rintro ⟨t, ⟨ht, h⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, by rw [extent_verts ht]; omega⟩

/-- The number of oblique triangles is a sum over the divisors of the products `i * j`. -/
theorem D_eq (k : ℕ) : D k = ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, ∑ _x ∈ (i * j).divisorsAntidiagonal,
    2 * ((k + 1 - max i j) + (k + 1 - (i + j))) := by
  have h := sum_reps k fun _ => 1
  rw [D_card, card_eq_sum_ones, h]; simp only [S, mul_one]

/-- The sum of the extents. -/
theorem E_eq (k : ℕ) : E k = ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, ∑ x ∈ (i * j).divisorsAntidiagonal,
    2 * ((k + 1 - max i j) * (x.1 + x.2) + (k + 1 - (i + j)) * max x.1 x.2) := by
  rw [E_sum]; exact sum_reps k id

/-- The number of right triangles for every `k` and `n`. -/
theorem T_formula (k n : ℕ) : T k n = k * (k + 1) * (n * (n + 1)) +
    ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, ∑ x ∈ (i * j).divisorsAntidiagonal,
      2 * ((k + 1 - max i j) * (n + 1 - (x.1 + x.2)) + (k + 1 - (i + j)) * (n + 1 - max x.1 x.2)) :=
  T_sum k n

theorem sum_linear (k n : ℕ) :
    ∑ t ∈ reps k, ((n : ℤ) + 1 - hi t) = (n + 1) * D k - E k := by
  rw [sum_sub_distrib, sum_const, D_card, E_sum, nsmul_eq_mul]
  push_cast
  rw [mul_comm]
  congr 1
  exact sum_congr rfl fun t ht => by have := hi_pos ht; omega

/-- The quadratic polynomial with its coefficients. -/
theorem coefficients (k n : ℕ) (hn : k ^ 2 ≤ n) :
    (T k n : ℤ) = k * (k + 1) * n ^ 2 + (k * (k + 1) + D k) * n + (D k - E k) := by
  have w : W k n = (n + 1) * D k - E k := by
    rw [← sum_linear, W]
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨r, g, s, l⟩ := mem_reps.1 ht
    have a := extent_triple r g s
    have b : (k : ℤ) * k ≤ n := by rw [← sq]; exact_mod_cast hn
    rw [l] at a
    exact max_eq_left (by linarith)
  rw [T_general, w]; ring

/-- One step before, the number exceeds the polynomial by `4`. -/
theorem excess (k : ℕ) (hk : 2 ≤ k) :
    (T k (k ^ 2 - 1) : ℤ) = k * (k + 1) * ((k ^ 2 - 1 : ℕ) : ℤ) ^ 2 +
      (k * (k + 1) + D k) * ((k ^ 2 - 1 : ℕ) : ℤ) + (D k - E k) + 4 := by
  obtain ⟨b, c, h, h'⟩ := quadratic k hk
  have h0 := h (k ^ 2) le_rfl
  have h1 := h (k ^ 2 + 1) (by omega)
  rw [coefficients k _ le_rfl] at h0
  rw [coefficients k _ (by omega)] at h1
  push_cast at h0 h1
  have hb : b = k * (k + 1) + D k := by linear_combination h0 - h1
  have hc : c = D k - E k := by subst hb; linear_combination -h0
  rw [h', hb, hc]

end RightTriangles

#print axioms RightTriangles.excess
#print axioms RightTriangles.coefficients
