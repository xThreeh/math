import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-! # Attacking pairs of kings, one row at a time -/

namespace AttackingKings

open Finset

/-- Two different squares, written in reading order, share a side or a corner. -/
def Attack (p q : ℕ × ℕ) : Prop :=
  (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1

instance (p q : ℕ × ℕ) : Decidable (Attack p q) := by unfold Attack; infer_instance

/-- The number of attacking pairs of a set of squares. Each pair is counted once, in reading order. -/
def pairs (S : Finset (ℕ × ℕ)) : ℕ := ((S ×ˢ S).filter fun x => Attack x.1 x.2).card

/-- The occupied columns of a row. -/
def row (S : Finset (ℕ × ℕ)) (r : ℕ) : Finset ℕ := (S.filter fun p => p.1 = r).image Prod.snd

/-- The pairs of consecutive columns. -/
def inside (B : Finset ℕ) : ℕ := (B.filter fun x => x + 1 ∈ B).card

/-- The pairs of columns at distance at most one. -/
def between (A B : Finset ℕ) : ℕ :=
  ((A ×ˢ B).filter fun x => x.1 ≤ x.2 + 1 ∧ x.2 ≤ x.1 + 1).card

/-- The board with `r` rows and `n` columns. -/
def board (r n : ℕ) : Finset (ℕ × ℕ) := range r ×ˢ range n

/-- Placements on `r + 1` rows with `j` attacking pairs whose last row is `B`. -/
def f (n r : ℕ) (B : Finset ℕ) (j : ℕ) : ℕ :=
  ((board (r + 1) n).powerset.filter fun S => row S r = B ∧ pairs S = j).card

/-- Placements on `r + 1` rows with `j` attacking pairs. -/
def e (n r j : ℕ) : ℕ := ((board (r + 1) n).powerset.filter fun S => pairs S = j).card

theorem mem_row {S : Finset (ℕ × ℕ)} {r x : ℕ} : x ∈ row S r ↔ (r, x) ∈ S := by
  simp [row]

theorem row_subset {r n i : ℕ} {S : Finset (ℕ × ℕ)} (h : S ⊆ board r n) : row S i ⊆ range n := by
  intro x hx
  have := h (mem_row.1 hx)
  simp only [board, mem_product] at this
  exact this.2

theorem pairs_eq (S : Finset (ℕ × ℕ)) :
    pairs S = ∑ p ∈ S, ∑ q ∈ S, if Attack p q then 1 else 0 := by
  rw [pairs, card_filter, sum_product]

/-- The pairs inside one row. -/
theorem pairs_row (r : ℕ) (B : Finset ℕ) : pairs ({r} ×ˢ B) = inside B := by
  rw [pairs, inside]
  symm
  refine card_bij (fun x _ => ((r, x), (r, x + 1))) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter] at hx
    simp only [mem_filter, mem_product, mem_singleton, true_and]
    exact ⟨⟨hx.1, hx.2⟩, Or.inr ⟨rfl, by simp⟩, by simp, by simp; omega, by simp⟩
  · intro x _ y _ h
    simpa using h
  · rintro ⟨⟨a, x⟩, ⟨b, y⟩⟩ h
    rw [mem_filter] at h
    simp only [mem_product, mem_singleton, Attack] at h
    obtain ⟨⟨⟨rfl, hx⟩, ⟨rfl, hy⟩⟩, h⟩ := h
    obtain rfl : y = x + 1 := by omega
    exact ⟨x, by simp [hx, hy], rfl⟩

/-- A new row adds the pairs inside it and the pairs with the previous row. -/
theorem pairs_union {r n : ℕ} {S : Finset (ℕ × ℕ)} (h : S ⊆ board (r + 1) n) (B : Finset ℕ) :
    pairs (S ∪ {r + 1} ×ˢ B) = pairs S + inside B + between (row S r) B := by
  have hS : ∀ p ∈ S, p.1 ≤ r := fun p hp => by
    have := h hp
    simp only [board, mem_product, mem_range] at this
    omega
  have d : Disjoint S ({r + 1} ×ˢ B) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have := hS p hp
    simp only [mem_product, mem_singleton] at hq
    omega
  have h1 : ∑ p ∈ {r + 1} ×ˢ B, ∑ q ∈ S, (if Attack p q then 1 else 0) = 0 := by
    refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => if_neg ?_
    have := hS q hq
    simp only [mem_product, mem_singleton] at hp
    simp only [Attack]
    omega
  have h2 : ∑ p ∈ S, ∑ q ∈ {r + 1} ×ˢ B, (if Attack p q then 1 else 0) = between (row S r) B := by
    rw [← sum_product (f := fun x : (ℕ × ℕ) × (ℕ × ℕ) => if Attack x.1 x.2 then 1 else 0),
      ← card_filter, between]
    symm
    refine card_bij (fun x _ => ((r, x.1), (r + 1, x.2))) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hx
      simp only [mem_filter, mem_product, mem_row] at hx
      simp [Attack, hx.1.1, hx.1.2, hx.2.1, hx.2.2]
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
      simpa using h
    · rintro ⟨⟨a, x⟩, ⟨b, y⟩⟩ h
      rw [mem_filter] at h
      simp only [mem_product, mem_singleton, Attack] at h
      obtain ⟨⟨ha, rfl, hy⟩, h⟩ := h
      obtain rfl : a = r := by have := hS _ ha; simp only at this; omega
      exact ⟨(x, y), by simp only [mem_filter, mem_product, mem_row]; exact ⟨⟨ha, hy⟩, h.2.2⟩, rfl⟩
  rw [pairs_eq (S ∪ _), sum_union d]
  simp_rw [sum_union d]
  rw [sum_add_distrib, sum_add_distrib, h1, h2, ← pairs_eq, ← pairs_eq, pairs_row]
  ring

/-- The first row. -/
theorem first_row (n : ℕ) {B : Finset ℕ} (hB : B ⊆ range n) (j : ℕ) :
    f n 0 B j = if j = inside B then 1 else 0 := by
  have key : ∀ S ⊆ board (0 + 1) n, row S 0 = B → S = {0} ×ˢ B := by
    rintro S hS rfl
    ext ⟨a, x⟩
    simp only [mem_product, mem_singleton, mem_row]
    constructor
    · intro h
      have := hS h
      simp only [board, mem_product, mem_range] at this
      obtain rfl : a = 0 := by omega
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact h
  have hr : row ({0} ×ˢ B) 0 = B := by ext x; simp [mem_row]
  have hs : ({0} : Finset ℕ) ×ˢ B ⊆ board (0 + 1) n := product_subset_product (by simp) hB
  rw [f]
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨{0} ×ˢ B, ?_⟩
    ext S
    simp only [mem_filter, mem_powerset, mem_singleton]
    constructor
    · exact fun h => key S h.1 h.2.1
    · rintro rfl; exact ⟨hs, hr, by rw [pairs_row, h]⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro S hS ⟨h1, h2⟩
    rw [key S (mem_powerset.1 hS) h1, pairs_row] at h2
    exact h h2.symm

/-- The recurrence of the rows. The condition says that the terms with a negative number of pairs vanish. -/
theorem next_row (n r : ℕ) {B : Finset ℕ} (hB : B ⊆ range n) (j : ℕ) :
    f n (r + 1) B j = ∑ A ∈ (range n).powerset,
      if inside B + between A B ≤ j then f n r A (j - inside B - between A B) else 0 := by
  have h1 : f n (r + 1) B j = ((board (r + 1) n).powerset.filter fun S =>
      pairs S + inside B + between (row S r) B = j).card := by
    symm
    refine card_bij' (fun S _ => S ∪ {r + 1} ×ˢ B) (fun S _ => S.filter fun p => p.1 ≤ r) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      refine ⟨union_subset (hS.1.trans (product_subset_product (by simp) (by simp)))
        (product_subset_product (by simp) hB), ?_, by rw [pairs_union hS.1]; exact hS.2⟩
      ext x
      simp only [mem_row, mem_union, mem_product, mem_singleton, true_and]
      refine or_iff_right fun h => ?_
      have := hS.1 h
      simp [board] at this
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      have hs : (S.filter fun p => p.1 ≤ r) ⊆ board (r + 1) n := by
        intro p hp
        have := hS.1 (mem_filter.1 hp).1
        have h' := (mem_filter.1 hp).2
        simp only [board, mem_product, mem_range] at this ⊢
        omega
      have hu : (S.filter fun p => p.1 ≤ r) ∪ {r + 1} ×ˢ B = S := by
        ext ⟨a, x⟩
        simp only [mem_union, mem_filter, mem_product, mem_singleton, ← hS.2.1, mem_row]
        constructor
        · rintro (h | ⟨rfl, h⟩)
          · exact h.1
          · exact h
        · intro h
          have := hS.1 h
          simp only [board, mem_product, mem_range] at this
          rcases Nat.lt_or_ge r a with h' | h'
          · obtain rfl : a = r + 1 := by omega
            exact Or.inr ⟨rfl, h⟩
          · exact Or.inl ⟨h, h'⟩
      refine ⟨hs, ?_⟩
      rw [← pairs_union hs, hu, hS.2.2]
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      ext ⟨a, x⟩
      simp only [mem_filter, mem_union, mem_product, mem_singleton]
      constructor
      · rintro ⟨h | ⟨rfl, _⟩, h'⟩
        · exact h
        · omega
      · intro h
        have := hS.1 h
        simp only [board, mem_product, mem_range] at this
        exact ⟨Or.inl h, by omega⟩
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      ext ⟨a, x⟩
      simp only [mem_union, mem_filter, mem_product, mem_singleton, ← hS.2.1, mem_row]
      constructor
      · rintro (h | ⟨rfl, h⟩)
        · exact h.1
        · exact h
      · intro h
        have := hS.1 h
        simp only [board, mem_product, mem_range] at this
        rcases Nat.lt_or_ge r a with h' | h'
        · obtain rfl : a = r + 1 := by omega
          exact Or.inr ⟨rfl, h⟩
        · exact Or.inl ⟨h, h'⟩
  rw [h1, card_eq_sum_card_fiberwise (f := fun S => row S r) (t := (range n).powerset)
    (fun S hS => by
      simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      exact mem_coe.2 (mem_powerset.2 (row_subset hS.1)))]
  refine sum_congr rfl fun A _ => ?_
  rw [filter_filter]
  split_ifs with h
  · rw [f]
    congr 1
    refine filter_congr fun S _ => ?_
    constructor
    · rintro ⟨h2, rfl⟩; exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, h2⟩; exact ⟨by omega, rfl⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro S _ ⟨h2, rfl⟩
    omega

/-- The sum over the last row. -/
theorem last_row (n r j : ℕ) : e n r j = ∑ B ∈ (range n).powerset, f n r B j := by
  rw [e, card_eq_sum_card_fiberwise (f := fun S => row S r) (t := (range n).powerset)
    (fun S hS => by
      simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      exact mem_coe.2 (mem_powerset.2 (row_subset hS.1)))]
  refine sum_congr rfl fun A _ => ?_
  rw [filter_filter, f]
  simp only [and_comm]

end AttackingKings
