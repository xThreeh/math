import RightTriangles.Oblique
import RightTriangles.Axis

/-! # The triangles of full length -/

open Finset

namespace RightTriangles

/-- The four triangles that touch both sides of a box of length `k² + 1` and have no leg parallel
to an axis. -/
def four (k : ℤ) : Finset Triple :=
  {((1, 0), (k * k + 1, k), (0, k)), ((k * k, 0), (k * k + 1, k), (0, k)),
   ((1, k), (0, 0), (k * k + 1, 0)), ((k * k, k), (0, 0), (k * k + 1, 0))}

theorem card_four {k : ℤ} (hk : 2 ≤ k) : #(four k) = 4 := by
  have h1 : (1 : ℤ) ≠ k * k := by nlinarith
  have h2 : (0 : ℤ) ≠ k := by omega
  have h3 : k ≠ 0 := by omega
  unfold four
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
    simp [h1, h2, h3]

theorem not_axis (k : ℕ) {e : ℤ} (hk : 2 ≤ k) (he : (k : ℤ) * k + 1 ≤ e) {t : Triple} :
    t ∈ full k e \ axis k e ↔ e = (k : ℤ) * k + 1 ∧ t ∈ four k := by
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have hkk : (4 : ℤ) ≤ (k : ℤ) * k := by nlinarith
  obtain ⟨⟨p, q⟩, ⟨a, b⟩, ⟨c, d⟩⟩ := t
  simp only [axis, full, mem_sdiff, mem_filter, mem_tri, Good, four, mem_insert, mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨hb, h1, h2⟩, h0, he'⟩, hx⟩
    have hx' : ¬ (a = p ∨ c = p) := fun h => hx ⟨⟨⟨hb, h1, h2⟩, h0, he'⟩, h⟩
    have key := oblique (k := k) h1 (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨kx, ky⟩ := key
    clear hx hx' h1
    have hK : 0 < (k : ℤ) * (k * k + 1) := by positivity
    rcases ky with ⟨y1, y2⟩ | ⟨y1, y2⟩ <;> rcases kx with ⟨x1, x2⟩ | ⟨x1, x2⟩ | ⟨x1, x2⟩ | ⟨x1, x2⟩ <;>
      rw [y1, y2, x1, x2] at h2 <;> first
      | (exfalso; linarith)
      | (clear h2 hK hk hk'; generalize (k : ℤ) * k = m at *; refine ⟨by omega, ?_⟩
         first
         | exact Or.inl ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩
         | exact Or.inr (Or.inl ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩)
         | exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩))
         | exact Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩)))
  · rintro ⟨rfl, h⟩
    have hK : 0 < (k : ℤ) * (k * k + 1) := by positivity
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ |
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ <;>
    · refine ⟨⟨⟨?_, by ring, by linarith⟩, by simp, by simp⟩, ?_⟩
      · generalize (k : ℤ) * k = m at *; omega
      · rintro ⟨-, h⟩; generalize (k : ℤ) * k = m at *; omega

theorem card_full (k : ℕ) {e : ℤ} (hk : 2 ≤ k) (he : (k : ℤ) * k + 1 ≤ e) :
    #(full k e) = 2 * (k * (k + 1)) + if e = (k : ℤ) * k + 1 then 4 else 0 := by
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have hs : axis k e ⊆ full k e := filter_subset _ _
  rw [← card_sdiff_add_card_eq_card hs, card_axis k (by nlinarith), add_comm]
  congr 1
  split_ifs with h
  · rw [← card_four hk']; congr 1; ext t; rw [not_axis k hk he]; simp [h]
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro t ht; exact h ((not_axis k hk he).1 ht).1

end RightTriangles
