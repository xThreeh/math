import RightTriangles.Extent
import Mathlib.NumberTheory.Divisors

/-!
# The number of oblique triangles and the sum of their extents

The legs have heights `±i` and `±j`, with `1 ≤ i, j ≤ k`, and widths `x` and `y` with
`x y = i j`. If the heights have the same sign, the extent is `x + y`, and if not, the larger of
`x` and `y`.
-/

open Finset

namespace RightTriangles

/-- The sum of `F` over the extents. -/
def S (k : ℕ) (F : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, ∑ x ∈ (i * j).divisorsAntidiagonal,
    2 * ((k + 1 - max i j) * F (x.1 + x.2) + (k + 1 - (i + j)) * F (max x.1 x.2))

abbrev Ix := (_ : ℕ × ℕ) × ((ℕ × ℕ) × ℕ)

def index (k : ℕ) (h : ℕ × ℕ → ℕ) : Finset Ix :=
  (Icc 1 k ×ˢ Icc 1 k).sigma fun p => (p.1 * p.2).divisorsAntidiagonal ×ˢ range (k + 1 - h p)

theorem mem_index {k : ℕ} {h : ℕ × ℕ → ℕ} {i j x y z : ℕ} :
    (⟨(i, j), ((x, y), z)⟩ : Ix) ∈ index k h ↔
      ((1 ≤ i ∧ i ≤ k) ∧ (1 ≤ j ∧ j ≤ k)) ∧ x * y = i * j ∧ z + h (i, j) ≤ k := by
  simp only [index, mem_sigma, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal, mem_range]
  constructor
  · rintro ⟨h1, ⟨h2, -⟩, h3⟩; exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, ⟨h2, Nat.mul_ne_zero (by omega) (by omega)⟩, by omega⟩

theorem sum_index (k : ℕ) (h : ℕ × ℕ → ℕ) (F : ℕ × ℕ → ℕ) :
    ∑ a ∈ index k h, F a.2.1 =
      ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, ∑ x ∈ (i * j).divisorsAntidiagonal, (k + 1 - h (i, j)) * F x := by
  rw [index, sum_sigma, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun x _ => ?_
  simp

/-- The four families, by the signs of the heights of the legs. -/
def f1 (a : Ix) : Triple :=
  ((a.2.1.2, a.2.2), (a.2.1.2 + a.2.1.1, a.2.2 + a.1.1), (0, a.2.2 + a.1.2))
def f2 (a : Ix) : Triple :=
  ((a.2.1.1, a.2.2 + max (a.1.1 : ℤ) a.1.2), (0, a.2.2 + max (a.1.1 : ℤ) a.1.2 - a.1.1),
    (a.2.1.1 + a.2.1.2, a.2.2 + max (a.1.1 : ℤ) a.1.2 - a.1.2))
def f3 (a : Ix) : Triple :=
  ((0, a.2.2 + a.1.1), (a.2.1.1, a.2.2), (a.2.1.2, a.2.2 + a.1.1 + a.1.2))
def f4 (a : Ix) : Triple :=
  ((max (a.2.1.1 : ℤ) a.2.1.2, a.2.2 + a.1.2),
    (max (a.2.1.1 : ℤ) a.2.1.2 - a.2.1.1, a.2.2 + a.1.2 + a.1.1),
    (max (a.2.1.1 : ℤ) a.2.1.2 - a.2.1.2, a.2.2))

theorem widths_pos {i j x y : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : x * y = i * j) : 0 < x ∧ 0 < y := by
  have : 0 < x * y := h ▸ Nat.mul_pos hi hj
  exact ⟨Nat.pos_of_mul_pos_right this, Nat.pos_of_mul_pos_left this⟩

/-- The signs of the widths follow from those of the heights. -/
theorem signs {a b c d : ℤ} (h : a * c + b * d = 0) (h' : 0 < a * d - b * c) (ha : a ≠ 0) (hc : c ≠ 0) :
    (0 < d → 0 < a) ∧ (d < 0 → a < 0) ∧ (0 < b → c < 0) ∧ (b < 0 → 0 < c) := by
  have e1 : a * (a * d - b * c) = d * (a ^ 2 + b ^ 2) := by linear_combination (-b) * h
  have e2 : c * (a * d - b * c) = -(b * (c ^ 2 + d ^ 2)) := by linear_combination d * h
  have p1 : 0 < a ^ 2 + b ^ 2 := by positivity
  have p2 : 0 < c ^ 2 + d ^ 2 := by positivity
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · exact pos_of_mul_pos_left (e1 ▸ mul_pos u p1) h'.le
  · by_contra v
    nlinarith [mul_nonneg (not_lt.1 v) h'.le, mul_neg_of_neg_of_pos u p1]
  · by_contra v
    nlinarith [mul_nonneg (not_lt.1 v) h'.le, mul_pos u p2]
  · by_contra v
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 v)) h'.le, mul_neg_of_neg_of_pos u p2]

/-- The heights of the legs are positive. -/
def Up1 (t : Triple) : Prop := 0 < t.2.1.2 - t.1.2
def Up2 (t : Triple) : Prop := 0 < t.2.2.2 - t.1.2
instance : DecidablePred Up1 := fun _ => by unfold Up1; infer_instance
instance : DecidablePred Up2 := fun _ => by unfold Up2; infer_instance

theorem heights {k : ℕ} {t : Triple} (h : t ∈ reps k) : t.2.1.2 ≠ t.1.2 ∧ t.2.2.2 ≠ t.1.2 := by
  obtain ⟨-, g, s, -⟩ := mem_reps.1 h
  have e := g.1
  have m : (t.2.1.1 - t.1.1) * (t.2.2.1 - t.1.1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 s.1) (sub_ne_zero.2 s.2)
  constructor <;> intro u <;> apply m <;> rw [u] at e <;> simpa using e

theorem fam1 (k : ℕ) (F : ℕ → ℕ) :
    ∑ t ∈ reps k with (Up1 t ∧ Up2 t), F (hi t).toNat =
      ∑ a ∈ index k (fun p => max p.1 p.2), F (a.2.1.1 + a.2.1.2) := by
  symm
  refine sum_bij (fun a _ => f1 a) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, ⟨x, y⟩, z⟩ ha
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_index.1 ha
    obtain ⟨px, py⟩ := widths_pos h1.1 h2.1 h3
    have h3' : (x : ℤ) * y = i * j := by exact_mod_cast h3
    have q : 0 < (x : ℤ) * j + i * y := by have := h1.1; have := h2.1; positivity
    rw [mem_filter, mem_reps]
    simp only [f1, Rows, Good, Slant, lo, Up1, Up2]
    refine ⟨⟨by omega, ⟨by linear_combination -h3', by linarith⟩, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨i, j⟩, ⟨x, y⟩, z⟩ _ ⟨⟨i', j'⟩, ⟨x', y'⟩, z'⟩ _ h
    simp only [f1, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : i = i' ∧ j = j' ∧ x = x' ∧ y = y' ∧ z = z' := by omega
    rfl
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩, ⟨c, d⟩⟩ ht
    rw [mem_filter, mem_reps] at ht
    simp only [Rows, Good, Slant, lo, Up1, Up2] at ht
    obtain ⟨⟨hr, ⟨g1, g2⟩, s, l⟩, u1, u2⟩ := ht
    obtain ⟨n1, -, n3, -⟩ := signs g1 g2 (by omega) (by omega)
    have n1 := n1 u2; have n3 := n3 u1
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - q by omega)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d - q by omega)
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - p by omega)
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(c - p) by omega)
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
    have e : ((x * y : ℕ) : ℤ) = (i * j : ℕ) := by
      push_cast; rw [← hi, ← hj, ← hx, ← hy]; linear_combination -g1
    refine ⟨⟨(i, j), ((x, y), z)⟩, mem_index.2 ⟨by omega, by exact_mod_cast e, by omega⟩, ?_⟩
    simp only [f1, Prod.mk.injEq]; omega
  · rintro ⟨⟨i, j⟩, ⟨x, y⟩, z⟩ _
    simp only [f1, hi]; congr 1; omega

theorem fam2 (k : ℕ) (F : ℕ → ℕ) :
    ∑ t ∈ reps k with (¬ Up1 t ∧ ¬ Up2 t), F (hi t).toNat =
      ∑ a ∈ index k (fun p => max p.1 p.2), F (a.2.1.1 + a.2.1.2) := by
  symm
  refine sum_bij (fun a _ => f2 a) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, ⟨x, y⟩, z⟩ ha
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_index.1 ha
    obtain ⟨px, py⟩ := widths_pos h1.1 h2.1 h3
    have h3' : (x : ℤ) * y = i * j := by exact_mod_cast h3
    have q : 0 < (x : ℤ) * j + i * y := by have := h1.1; have := h2.1; positivity
    rw [mem_filter, mem_reps]
    simp only [f2, Rows, Good, Slant, lo, Up1, Up2]
    refine ⟨⟨by omega, ⟨by linear_combination -h3', by linarith⟩, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨i, j⟩, ⟨x, y⟩, z⟩ _ ⟨⟨i', j'⟩, ⟨x', y'⟩, z'⟩ _ h
    simp only [f2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : i = i' ∧ j = j' ∧ x = x' ∧ y = y' ∧ z = z' := by omega
    rfl
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩, ⟨c, d⟩⟩ ht
    have hh := heights (mem_filter.1 ht).1
    rw [mem_filter, mem_reps] at ht
    simp only [Rows, Good, Slant, lo, Up1, Up2] at ht hh
    obtain ⟨⟨hr, ⟨g1, g2⟩, s, l⟩, u1, u2⟩ := ht
    obtain ⟨-, n1, -, n3⟩ := signs g1 g2 (by omega) (by omega)
    have n1 := n1 (by omega); have n3 := n3 (by omega)
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(b - q) by omega)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(d - q) by omega)
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(a - p) by omega)
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c - p by omega)
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ min b d by omega)
    have e : ((x * y : ℕ) : ℤ) = (i * j : ℕ) := by
      push_cast; rw [← hi, ← hj, ← hx, ← hy]; linear_combination -g1
    refine ⟨⟨(i, j), ((x, y), z)⟩, mem_index.2 ⟨by omega, by exact_mod_cast e, by omega⟩, ?_⟩
    simp only [f2, Prod.mk.injEq]; omega
  · rintro ⟨⟨i, j⟩, ⟨x, y⟩, z⟩ _
    simp only [f2, hi]; congr 1; omega

theorem fam3 (k : ℕ) (F : ℕ → ℕ) :
    ∑ t ∈ reps k with (¬ Up1 t ∧ Up2 t), F (hi t).toNat =
      ∑ a ∈ index k (fun p => p.1 + p.2), F (max a.2.1.1 a.2.1.2) := by
  symm
  refine sum_bij (fun a _ => f3 a) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, ⟨x, y⟩, z⟩ ha
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_index.1 ha
    obtain ⟨px, py⟩ := widths_pos h1.1 h2.1 h3
    have h3' : (x : ℤ) * y = i * j := by exact_mod_cast h3
    have q : 0 < (x : ℤ) * j + i * y := by have := h1.1; have := h2.1; positivity
    rw [mem_filter, mem_reps]
    simp only [f3, Rows, Good, Slant, lo, Up1, Up2]
    refine ⟨⟨by omega, ⟨by linear_combination h3', by linarith⟩, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨i, j⟩, ⟨x, y⟩, z⟩ _ ⟨⟨i', j'⟩, ⟨x', y'⟩, z'⟩ _ h
    simp only [f3, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : i = i' ∧ j = j' ∧ x = x' ∧ y = y' ∧ z = z' := by omega
    rfl
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩, ⟨c, d⟩⟩ ht
    have hh := heights (mem_filter.1 ht).1
    rw [mem_filter, mem_reps] at ht
    simp only [Rows, Good, Slant, lo, Up1, Up2] at ht hh
    obtain ⟨⟨hr, ⟨g1, g2⟩, s, l⟩, u1, u2⟩ := ht
    obtain ⟨n1, -, -, n3⟩ := signs g1 g2 (by omega) (by omega)
    have n1 := n1 (by omega); have n3 := n3 (by omega)
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(b - q) by omega)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d - q by omega)
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - p by omega)
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c - p by omega)
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b by omega)
    have e : ((x * y : ℕ) : ℤ) = (i * j : ℕ) := by
      push_cast; rw [← hi, ← hj, ← hx, ← hy]; linear_combination g1
    refine ⟨⟨(i, j), ((x, y), z)⟩, mem_index.2 ⟨by omega, by exact_mod_cast e, by omega⟩, ?_⟩
    simp only [f3, Prod.mk.injEq]; omega
  · rintro ⟨⟨i, j⟩, ⟨x, y⟩, z⟩ _
    simp only [f3, hi]; congr 1; omega

theorem fam4 (k : ℕ) (F : ℕ → ℕ) :
    ∑ t ∈ reps k with (Up1 t ∧ ¬ Up2 t), F (hi t).toNat =
      ∑ a ∈ index k (fun p => p.1 + p.2), F (max a.2.1.1 a.2.1.2) := by
  symm
  refine sum_bij (fun a _ => f4 a) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, ⟨x, y⟩, z⟩ ha
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_index.1 ha
    obtain ⟨px, py⟩ := widths_pos h1.1 h2.1 h3
    have h3' : (x : ℤ) * y = i * j := by exact_mod_cast h3
    have q : 0 < (x : ℤ) * j + i * y := by have := h1.1; have := h2.1; positivity
    rw [mem_filter, mem_reps]
    simp only [f4, Rows, Good, Slant, lo, Up1, Up2]
    refine ⟨⟨by omega, ⟨by linear_combination h3', by linarith⟩, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨i, j⟩, ⟨x, y⟩, z⟩ _ ⟨⟨i', j'⟩, ⟨x', y'⟩, z'⟩ _ h
    simp only [f4, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : i = i' ∧ j = j' ∧ x = x' ∧ y = y' ∧ z = z' := by omega
    rfl
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩, ⟨c, d⟩⟩ ht
    have hh := heights (mem_filter.1 ht).1
    rw [mem_filter, mem_reps] at ht
    simp only [Rows, Good, Slant, lo, Up1, Up2] at ht hh
    obtain ⟨⟨hr, ⟨g1, g2⟩, s, l⟩, u1, u2⟩ := ht
    obtain ⟨-, n1, n3, -⟩ := signs g1 g2 (by omega) (by omega)
    have n1 := n1 (by omega); have n3 := n3 (by omega)
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - q by omega)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(d - q) by omega)
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(a - p) by omega)
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(c - p) by omega)
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d by omega)
    have e : ((x * y : ℕ) : ℤ) = (i * j : ℕ) := by
      push_cast; rw [← hi, ← hj, ← hx, ← hy]; linear_combination g1
    refine ⟨⟨(i, j), ((x, y), z)⟩, mem_index.2 ⟨by omega, by exact_mod_cast e, by omega⟩, ?_⟩
    simp only [f4, Prod.mk.injEq]; omega
  · rintro ⟨⟨i, j⟩, ⟨x, y⟩, z⟩ _
    simp only [f4, hi]; congr 1; omega

theorem sum_reps (k : ℕ) (F : ℕ → ℕ) : ∑ t ∈ reps k, F (hi t).toNat = S k F := by
  rw [← sum_filter_add_sum_filter_not (reps k) Up1, ← sum_filter_add_sum_filter_not (filter Up1 _) Up2,
    ← sum_filter_add_sum_filter_not (filter (fun t => ¬ Up1 t) _) Up2]
  simp only [filter_filter]
  rw [fam1, fam2, fam3, fam4, sum_index k (fun p => max p.1 p.2) (fun x => F (x.1 + x.2)),
    sum_index k (fun p => p.1 + p.2) (fun x => F (max x.1 x.2))]
  simp only [S, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  ring

theorem T_sum (k n : ℕ) : T k n = k * (k + 1) * (n * (n + 1)) + S k (fun e => n + 1 - e) := by
  have h := T_general k n
  have w : W k n = (S k (fun e => n + 1 - e) : ℕ) := by
    rw [← sum_reps, W]; push_cast
    refine sum_congr rfl fun t ht => ?_
    have := hi_pos ht; omega
  rw [w] at h; exact_mod_cast h

end RightTriangles
