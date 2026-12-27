import RightTriangles.Full
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The oblique triangles and their extent

A triangle is oblique if none of its legs is parallel to an axis. In a strip of height `k` its
extent is at most `k² + 1`, so that up to translation there is a finite number of them, and the
triangles of the grid are counted with their extents.
-/

open Finset

namespace RightTriangles

/-- The smallest and the largest abscissa. -/
def lo (t : Triple) : ℤ := min t.1.1 (min t.2.1.1 t.2.2.1)
def hi (t : Triple) : ℤ := max t.1.1 (max t.2.1.1 t.2.2.1)

def Rows (k : ℕ) (t : Triple) : Prop :=
  (0 ≤ t.1.2 ∧ t.1.2 ≤ k) ∧ (0 ≤ t.2.1.2 ∧ t.2.1.2 ≤ k) ∧ (0 ≤ t.2.2.2 ∧ t.2.2.2 ≤ k)

def Slant (t : Triple) : Prop := t.2.1.1 ≠ t.1.1 ∧ t.2.2.1 ≠ t.1.1

instance : DecidablePred Slant := fun _ => by unfold Slant; infer_instance

theorem extent_triple {k : ℕ} {t : Triple} (hr : Rows k t) (hg : Good t) (hs : Slant t) :
    hi t - lo t ≤ (k : ℤ) * k + 1 := by
  obtain ⟨⟨p, q⟩, ⟨a, b⟩, ⟨c, d⟩⟩ := t
  simp only [Rows, Good, Slant, hi, lo] at *
  by_contra hc
  have key := oblique (k := k) (a := a - p) (b := b - q) (c := c - p) (d := d - q) hg.1
    (by omega) (by omega) (by omega) (by omega)
    (by generalize (k : ℤ) * k = m at *; omega)
  obtain ⟨kx, -⟩ := key
  clear hg hr hs
  have h0 : 0 ≤ (k : ℤ) * k := by positivity
  generalize (k : ℤ) * k = m at hc kx h0
  rcases kx with h | h | h | h <;> omega

/-- One for each class of oblique triangles up to translation: the one that starts at the left
side. -/
def reps (k : ℕ) : Finset Triple := {t ∈ tri k 0 ((k : ℤ) * k + 1) | Slant t ∧ lo t = 0}

theorem mem_reps {k : ℕ} {t : Triple} :
    t ∈ reps k ↔ Rows k t ∧ Good t ∧ Slant t ∧ lo t = 0 := by
  constructor
  · intro h
    simp only [reps, mem_filter, mem_tri] at h
    exact ⟨⟨h.1.1.1.2, h.1.1.2.1.2, h.1.1.2.2.2⟩, h.1.2, h.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have := extent_triple h1 h2 h3
    simp only [reps, mem_filter, mem_tri]
    refine ⟨⟨?_, h2⟩, h3, h4⟩
    simp only [Rows, hi, lo] at *
    generalize (k : ℤ) * k = m at *
    omega

theorem hi_pos {k : ℕ} {t : Triple} (h : t ∈ reps k) : 1 ≤ hi t := by
  obtain ⟨-, -, h3, h4⟩ := mem_reps.1 h
  simp only [Slant, hi, lo] at *; omega

theorem full_sdiff (k : ℕ) (e : ℤ) : full k e \ axis k e = {t ∈ reps k | hi t = e} := by
  ext t
  rw [mem_filter, mem_reps]
  simp only [mem_filter, axis, full, mem_sdiff, mem_tri, Rows, Slant, hi, lo]
  constructor
  · rintro ⟨⟨⟨h, g⟩, h'⟩, hx⟩
    have hx' : ¬ (t.2.1.1 = t.1.1 ∨ t.2.2.1 = t.1.1) := fun u => hx ⟨⟨⟨h, g⟩, h'⟩, u⟩
    refine ⟨⟨?_, g, ?_, ?_⟩, ?_⟩ <;> omega
  · rintro ⟨⟨h1, g, h3, h4⟩, h5⟩
    refine ⟨⟨⟨?_, g⟩, ?_⟩, ?_⟩
    · omega
    · omega
    · rintro ⟨-, u⟩; omega

theorem card_full_reps (k : ℕ) {e : ℤ} (he : 0 < e) :
    (#(full k e) : ℤ) = 2 * (k * (k + 1)) + ∑ t ∈ reps k, if hi t = e then 1 else 0 := by
  have hs : axis k e ⊆ full k e := filter_subset _ _
  rw [← card_sdiff_add_card_eq_card hs, card_axis k he, full_sdiff, sum_boole]
  push_cast; ring

/-- Each oblique triangle of extent `h` has `n + 1 - h` translates in the grid. -/
def W (k n : ℕ) : ℤ := ∑ t ∈ reps k, max ((n : ℤ) + 1 - hi t) 0

theorem W_step (k n : ℕ) :
    W k (n + 2) + W k n = 2 * W k (n + 1) + ∑ t ∈ reps k, if hi t = (n : ℤ) + 2 then 1 else 0 := by
  simp only [W, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  push_cast; split_ifs <;> omega

theorem tri_zero (k : ℕ) : tri k 0 0 = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨h, g⟩ := mem_tri.1 ht
  have e1 : t.2.1.1 - t.1.1 = 0 := by omega
  have e2 : t.2.2.1 - t.1.1 = 0 := by omega
  have := g.2; rw [e1, e2] at this; simp at this

theorem tri_one (k : ℕ) : tri k 0 1 = full k 1 := by
  ext t
  simp only [full, mem_filter]
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  obtain ⟨h, g⟩ := mem_tri.1 h
  by_contra hc
  have e1 : t.2.1.1 - t.1.1 = 0 := by omega
  have e2 : t.2.2.1 - t.1.1 = 0 := by omega
  have := g.2; rw [e1, e2] at this; simp at this

theorem T_general (k n : ℕ) : (T k n : ℤ) = k * (k + 1) * (n * (n + 1)) + W k n := by
  have h0 : W k 0 = 0 := by
    refine sum_eq_zero fun t ht => ?_
    have := hi_pos ht; push_cast; omega
  have h1 : W k 1 = ∑ t ∈ reps k, if hi t = (1 : ℤ) then 1 else 0 := by
    refine sum_congr rfl fun t ht => ?_
    have := hi_pos ht; push_cast; split_ifs <;> omega
  have key : ∀ n : ℕ, (#(tri k 0 n) : ℤ) = k * (k + 1) * (n * (n + 1)) + W k n ∧
      (#(tri k 0 (n + 1 : ℕ)) : ℤ) = k * (k + 1) * ((n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) + W k (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [tri_zero, h0]
      · have := card_full_reps k (e := 1) (by norm_num)
        rw [← tri_one, ← h1] at this
        push_cast; linear_combination this
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have s := second_diff k n
      have s' : (#(tri k 0 ((n : ℤ) + 2)) : ℤ) + #(tri k 0 n) =
          2 * #(tri k 0 ((n : ℤ) + 1)) + #(full k ((n : ℤ) + 2)) := by exact_mod_cast s
      rw [card_full_reps k (by positivity)] at s'
      have w := W_step k n
      obtain ⟨a, b⟩ := ih
      push_cast at a b ⊢
      rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, show n + 1 + 1 = n + 2 by ring]
      linear_combination s' - w - a + 2 * b
  rw [T_eq]; exact (key n).1

end RightTriangles
