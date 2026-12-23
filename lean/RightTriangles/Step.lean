import RightTriangles.Basic

open Finset

namespace RightTriangles

/-! ### The second difference counts the triangles that touch both sides -/

theorem tri_shift (k : ℕ) (a b c : ℤ) : #(tri k (a + c) (b + c)) = #(tri k a b) := by
  symm
  refine card_nbij'
    (fun t => ((t.1.1 + c, t.1.2), (t.2.1.1 + c, t.2.1.2), (t.2.2.1 + c, t.2.2.2)))
    (fun t => ((t.1.1 - c, t.1.2), (t.2.1.1 - c, t.2.1.2), (t.2.2.1 - c, t.2.2.2))) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_coe, mem_tri, Good, add_sub_add_right_eq_sub] at ht ⊢
    refine ⟨?_, ht.2⟩; omega
  · intro t ht
    simp only [mem_coe, mem_tri, Good, sub_sub_sub_cancel_right] at ht ⊢
    refine ⟨?_, ht.2⟩; omega
  · intro t _; simp
  · intro t _; simp

/-- The triangles that touch both vertical sides of the box. -/
def full (k : ℕ) (e : ℤ) : Finset Triple :=
  {t ∈ tri k 0 e | (t.1.1 = 0 ∨ t.2.1.1 = 0 ∨ t.2.2.1 = 0) ∧
    (t.1.1 = e ∨ t.2.1.1 = e ∨ t.2.2.1 = e)}

theorem second_diff (k : ℕ) (n : ℤ) :
    #(tri k 0 (n + 2)) + #(tri k 0 n) = 2 * #(tri k 0 (n + 1)) + #(full k (n + 2)) := by
  have h1 : #(tri k 1 (n + 2)) = #(tri k 0 (n + 1)) := by
    have := tri_shift k 0 (n + 1) 1
    rwa [zero_add, show n + 1 + 1 = n + 2 by ring] at this
  have h2 : #(tri k 1 (n + 1)) = #(tri k 0 n) := by
    have := tri_shift k 0 n 1
    rwa [zero_add] at this
  have hi : tri k 1 (n + 2) ∩ tri k 0 (n + 1) = tri k 1 (n + 1) := by
    ext t; simp only [mem_inter, mem_tri]
    constructor
    · rintro ⟨⟨_, g⟩, _, _⟩; refine ⟨?_, g⟩; omega
    · rintro ⟨_, g⟩; refine ⟨⟨?_, g⟩, ?_, g⟩ <;> omega
  have hu : tri k 0 (n + 2) \ (tri k 1 (n + 2) ∪ tri k 0 (n + 1)) = full k (n + 2) := by
    ext t; simp only [full, mem_sdiff, mem_union, mem_filter, mem_tri]
    constructor
    · rintro ⟨⟨a, g⟩, b⟩
      push Not at b
      refine ⟨⟨a, g⟩, ?_, ?_⟩
      · by_contra hc; exact b.1 (by omega) g
      · by_contra hc; exact b.2 (by omega) g
    · rintro ⟨⟨a, g⟩, b⟩
      refine ⟨⟨a, g⟩, ?_⟩
      rintro (⟨c, _⟩ | ⟨c, _⟩) <;> omega
  have hs : tri k 1 (n + 2) ∪ tri k 0 (n + 1) ⊆ tri k 0 (n + 2) := by
    intro t; simp only [mem_union, mem_tri]
    rintro (⟨_, g⟩ | ⟨_, g⟩) <;> refine ⟨?_, g⟩ <;> omega
  have c1 := card_union_add_card_inter (tri k 1 (n + 2)) (tri k 0 (n + 1))
  have c2 := card_sdiff_add_card_eq_card hs
  rw [hi] at c1; rw [hu] at c2
  omega

end RightTriangles
