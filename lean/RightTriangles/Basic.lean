import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Right triangles in a grid of fixed height

`T k n` is the number of right triangles with vertices in `{0, ..., n} × {0, ..., k}`.
-/

open Finset

namespace RightTriangles

/-- Three points form a right triangle if two of them, seen from the third, are in
perpendicular directions. -/
def IsRight (s : Finset (ℤ × ℤ)) : Prop :=
  ∃ P A B : ℤ × ℤ, s = {P, A, B} ∧ A ≠ P ∧ B ≠ P ∧
    (A.1 - P.1) * (B.1 - P.1) + (A.2 - P.2) * (B.2 - P.2) = 0

/-- The points `(x, y)` with `0 ≤ x ≤ n` and `0 ≤ y ≤ k`. -/
def grid (k n : ℕ) : Finset (ℤ × ℤ) := Icc 0 (n : ℤ) ×ˢ Icc 0 (k : ℤ)

open Classical in
/-- The number of right triangles with vertices in the grid. -/
noncomputable def T (k n : ℕ) : ℕ := #{s ∈ (grid k n).powersetCard 3 | IsRight s}

/-! ### One ordered triple for each triangle -/

abbrev Triple := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

/-- The vertex of the right angle and the other two in positive order. -/
def Good (t : Triple) : Prop :=
  (t.2.1.1 - t.1.1) * (t.2.2.1 - t.1.1) + (t.2.1.2 - t.1.2) * (t.2.2.2 - t.1.2) = 0 ∧
  0 < (t.2.1.1 - t.1.1) * (t.2.2.2 - t.1.2) - (t.2.1.2 - t.1.2) * (t.2.2.1 - t.1.1)

instance : DecidablePred Good := fun _ => by unfold Good; infer_instance

def box (k : ℕ) (a b : ℤ) : Finset (ℤ × ℤ) := Icc a b ×ˢ Icc 0 (k : ℤ)

def tri (k : ℕ) (a b : ℤ) : Finset Triple :=
  {t ∈ box k a b ×ˢ box k a b ×ˢ box k a b | Good t}

theorem mem_tri {k : ℕ} {a b : ℤ} {t : Triple} : t ∈ tri k a b ↔
    (((a ≤ t.1.1 ∧ t.1.1 ≤ b) ∧ 0 ≤ t.1.2 ∧ t.1.2 ≤ k) ∧
     ((a ≤ t.2.1.1 ∧ t.2.1.1 ≤ b) ∧ 0 ≤ t.2.1.2 ∧ t.2.1.2 ≤ k) ∧
     ((a ≤ t.2.2.1 ∧ t.2.2.1 ≤ b) ∧ 0 ≤ t.2.2.2 ∧ t.2.2.2 ≤ k)) ∧ Good t := by
  simp only [tri, box, mem_filter, mem_product, mem_Icc]


theorem good_ne {t : Triple} (h : Good t) : t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1 ∧ t.2.1 ≠ t.2.2 := by
  obtain ⟨⟨p, q⟩, ⟨a, b⟩, ⟨c, d⟩⟩ := t
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [mul_comm] at h2

theorem sq_add_sq_zero {a b : ℤ} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  · nlinarith [mul_self_nonneg a, mul_self_nonneg b]

/-- In a right triangle the other two angles are not right. -/
theorem no_second {p q a b c d : ℤ} (h : (a - p) * (c - p) + (b - q) * (d - q) = 0)
    (hx : (a - p) * (d - q) - (b - q) * (c - p) ≠ 0) :
    (p - a) * (c - a) + (q - b) * (d - b) ≠ 0 := by
  intro h'
  obtain ⟨h1, h2⟩ := sq_add_sq_zero (a := a - p) (b := b - q) (by linear_combination h + h')
  rw [h1, h2] at hx; simp at hx

theorem good_inj {s t : Triple} (hs : Good s) (ht : Good t)
    (h : ({s.1, s.2.1, s.2.2} : Finset (ℤ × ℤ)) = {t.1, t.2.1, t.2.2}) : s = t := by
  obtain ⟨n1, n2, n3⟩ := good_ne hs
  obtain ⟨P, A, B⟩ := s
  obtain ⟨Q, C, D⟩ := t
  simp only at h n1 n2 n3
  have hP : P ∈ ({Q, C, D} : Finset (ℤ × ℤ)) := h ▸ by simp
  have hA : A ∈ ({Q, C, D} : Finset (ℤ × ℤ)) := h ▸ by simp
  have hB : B ∈ ({Q, C, D} : Finset (ℤ × ℤ)) := h ▸ by simp
  simp only [mem_insert, mem_singleton] at hP hA hB
  obtain ⟨s1, s2⟩ := hs
  obtain ⟨t1, t2⟩ := ht
  simp only at s1 s2 t1 t2
  have k1 := no_second t1 t2.ne'
  have k2 := no_second (p := Q.1) (q := Q.2) (a := D.1) (b := D.2) (c := C.1) (d := C.2)
    (by linear_combination t1) (by intro h; linarith)
  rcases hP with rfl | rfl | rfl
  · rcases hA with rfl | rfl | rfl
    · exact absurd rfl n1
    · rcases hB with rfl | rfl | rfl
      · exact absurd rfl n2
      · exact absurd rfl n3
      · rfl
    · rcases hB with rfl | rfl | rfl
      · exact absurd rfl n2
      · linarith
      · exact absurd rfl n3
  · rcases hA with rfl | rfl | rfl
    · rcases hB with rfl | rfl | rfl
      · exact absurd rfl n3
      · exact absurd rfl n2
      · exact absurd s1 k1
    · exact absurd rfl n1
    · rcases hB with rfl | rfl | rfl
      · exact absurd (by linear_combination s1) k1
      · exact absurd rfl n2
      · exact absurd rfl n3
  · rcases hA with rfl | rfl | rfl
    · rcases hB with rfl | rfl | rfl
      · exact absurd rfl n3
      · exact absurd s1 k2
      · exact absurd rfl n2
    · rcases hB with rfl | rfl | rfl
      · exact absurd (by linear_combination s1) k2
      · exact absurd rfl n3
      · exact absurd rfl n2
    · exact absurd rfl n1

theorem T_eq (k n : ℕ) : T k n = #(tri k 0 n) := by
  classical
  symm
  unfold T
  refine card_bij (fun t _ => {t.1, t.2.1, t.2.2}) ?_ ?_ ?_
  · intro t ht
    obtain ⟨n1, n2, n3⟩ := good_ne (mem_tri.1 ht).2
    simp only [tri, mem_filter, mem_product] at ht
    simp only [mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, t.1, t.2.1, t.2.2, rfl, n1, n2, ht.2.1⟩
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [ht.1.1, ht.1.2.1, ht.1.2.2]
    · exact card_eq_three.2 ⟨_, _, _, n1.symm, n2.symm, n3, rfl⟩
  · intro s hs t ht h
    exact good_inj (mem_tri.1 hs).2 (mem_tri.1 ht).2 h
  · intro s hs
    simp only [mem_filter, mem_powersetCard] at hs
    obtain ⟨⟨hsub, -⟩, P, A, B, rfl, hA, hB, h⟩ := hs
    have hP' := hsub (show P ∈ _ by simp)
    have hA' := hsub (show A ∈ _ by simp)
    have hB' := hsub (show B ∈ _ by simp)
    have hx : (A.1 - P.1) * (B.2 - P.2) - (A.2 - P.2) * (B.1 - P.1) ≠ 0 := by
      intro h0
      have e : ((A.1 - P.1) ^ 2 + (A.2 - P.2) ^ 2) * ((B.1 - P.1) ^ 2 + (B.2 - P.2) ^ 2) = 0 := by
        linear_combination ((A.1 - P.1) * (B.1 - P.1) + (A.2 - P.2) * (B.2 - P.2)) * h +
          ((A.1 - P.1) * (B.2 - P.2) - (A.2 - P.2) * (B.1 - P.1)) * h0
      rcases mul_eq_zero.1 e with e | e
      · obtain ⟨u, v⟩ := sq_add_sq_zero (a := A.1 - P.1) (b := A.2 - P.2) (by linear_combination e)
        exact hA (Prod.ext (by linarith) (by linarith))
      · obtain ⟨u, v⟩ := sq_add_sq_zero (a := B.1 - P.1) (b := B.2 - P.2) (by linear_combination e)
        exact hB (Prod.ext (by linarith) (by linarith))
    rcases lt_or_gt_of_ne hx with hx | hx
    · refine ⟨(P, B, A), ?_, ?_⟩
      · simp only [tri, mem_filter, mem_product]
        exact ⟨⟨hP', hB', hA'⟩, by simp only [Good]; constructor <;> linarith⟩
      · simp only; rw [pair_comm]
    · refine ⟨(P, A, B), ?_, rfl⟩
      simp only [tri, mem_filter, mem_product]
      exact ⟨⟨hP', hA', hB'⟩, by simp only [Good]; constructor <;> linarith⟩

end RightTriangles
