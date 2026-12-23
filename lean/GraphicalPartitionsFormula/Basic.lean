import Mathlib

/-!
# Partitions with many parts

Combinatorial half of the identity `A000569(n) = A320921(n) + A000070(n-2)`:
the partitions of `2n` with at least `n + 2` parts are counted by `∑_{j=0}^{n-2} p(j)`.

Key bijection: if `j ≤ k`, partitions of `j + k` into exactly `k` parts correspond to
partitions of `j` (subtract one from every part and drop the zeros).
-/

open Finset

namespace GraphicalPartitionsFormula

/-- Subtract one from every part and drop the zeros. -/
def down {j k : ℕ} (p : Nat.Partition (j + k)) (hp : p.parts.card = k) : Nat.Partition j where
  parts := (p.parts.map (· - 1)).filter (· ≠ 0)
  parts_pos := by
    intro i hi
    simp only [Multiset.mem_filter] at hi
    omega
  parts_sum := by
    have h1 : ((p.parts.map (· - 1)).filter (· ≠ 0)).sum = (p.parts.map (· - 1)).sum := by
      have key : ∀ s : Multiset ℕ, (s.filter (· ≠ 0)).sum = s.sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          by_cases ha : a = 0
          · subst ha; simp [ih]
          · simp [ha, ih]
      exact key _
    have h2 : (p.parts.map (· - 1)).sum + p.parts.card = p.parts.sum := by
      have key : ∀ s : Multiset ℕ, (∀ i ∈ s, 0 < i) → (s.map (· - 1)).sum + s.card = s.sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          intro hs
          have ha := hs a (Multiset.mem_cons_self a s)
          have := ih (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
          omega
      exact key p.parts (fun i hi => p.parts_pos hi)
    rw [h1]
    have := p.parts_sum
    omega

lemma card_le_sum (s : Multiset ℕ) (hs : ∀ i ∈ s, 0 < i) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have := ih (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
    simp only [Multiset.sum_cons, Multiset.card_cons]
    omega

/-- Add one to every part and pad with ones up to `k` parts. -/
def up {j k : ℕ} (hjk : j ≤ k) (q : Nat.Partition j) : Nat.Partition (j + k) where
  parts := q.parts.map (· + 1) + Multiset.replicate (k - q.parts.card) 1
  parts_pos := by
    intro i hi
    simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate] at hi
    rcases hi with ⟨a, _, rfl⟩ | ⟨_, rfl⟩ <;> omega
  parts_sum := by
    have hc : q.parts.card ≤ j := by
      have := card_le_sum q.parts (fun i hi => q.parts_pos hi); rwa [q.parts_sum] at this
    have hm : (q.parts.map (· + 1)).sum = q.parts.sum + q.parts.card := by
      rw [Multiset.sum_map_add]
      simp
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, hm, q.parts_sum]
    omega

lemma up_card {j k : ℕ} (hjk : j ≤ k) (q : Nat.Partition j) : (up hjk q).parts.card = k := by
  have hc : q.parts.card ≤ j := by
      have := card_le_sum q.parts (fun i hi => q.parts_pos hi); rwa [q.parts_sum] at this
  simp only [up, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
  omega

lemma down_up {j k : ℕ} (hjk : j ≤ k) (q : Nat.Partition j) :
    down (up hjk q) (up_card hjk q) = q := by
  ext1
  simp only [down, up, Multiset.map_add, Multiset.map_map, Multiset.map_replicate,
    Multiset.filter_add]
  have h1 : (q.parts.map ((· - 1) ∘ (· + 1))).filter (· ≠ 0) = q.parts := by
    have : q.parts.map ((· - 1) ∘ (· + 1)) = q.parts := by
      conv_rhs => rw [← Multiset.map_id q.parts]
      apply Multiset.map_congr rfl
      intro x _
      simp
    rw [this, Multiset.filter_eq_self]
    intro x hx
    have := q.parts_pos hx
    omega
  have h2 : (Multiset.replicate (k - q.parts.card) ((· - 1) (1 : ℕ))).filter (· ≠ 0) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro x hx
    rw [Multiset.mem_replicate] at hx
    simp [hx.2]
  rw [h1, h2, add_zero]

lemma up_down {j k : ℕ} (hjk : j ≤ k) (p : Nat.Partition (j + k)) (hp : p.parts.card = k) :
    up hjk (down p hp) = p := by
  ext1
  simp only [up, down]
  -- split the parts of `p` into ones and parts at least two
  have hsplit : p.parts = p.parts.filter (· ≠ 1) + p.parts.filter (fun x => ¬ x ≠ 1) :=
    (Multiset.filter_add_not _ _).symm
  have hones : p.parts.filter (fun x => ¬ x ≠ 1) =
      Multiset.replicate (p.parts.filter (fun x => ¬ x ≠ 1)).card 1 := by
    apply Multiset.eq_replicate_card.mpr
    intro x hx
    simp only [Multiset.mem_filter] at hx
    omega
  have hbig : ((p.parts.map (· - 1)).filter (· ≠ 0)).map (· + 1) = p.parts.filter (· ≠ 1) := by
    rw [Multiset.filter_map, Multiset.map_map]
    have : (p.parts.filter ((· ≠ 0) ∘ (· - 1))) = p.parts.filter (· ≠ 1) := by
      apply Multiset.filter_congr
      intro x hx
      have := p.parts_pos hx
      simp only [Function.comp]
      omega
    rw [this]
    conv_rhs => rw [← Multiset.map_id (p.parts.filter (· ≠ 1))]
    apply Multiset.map_congr rfl
    intro x hx
    simp only [Multiset.mem_filter] at hx
    have := p.parts_pos hx.1
    simp only [Function.comp, id]
    omega
  have hcard : ((p.parts.map (· - 1)).filter (· ≠ 0)).card = (p.parts.filter (· ≠ 1)).card := by
    rw [← Multiset.card_map (· + 1), hbig]
  have htot : (p.parts.filter (· ≠ 1)).card + (p.parts.filter (fun x => ¬ x ≠ 1)).card = k := by
    rw [← Multiset.card_add, ← hsplit, hp]
  rw [hbig, hcard]
  conv_rhs => rw [hsplit, hones]
  congr 2
  omega

/-- For `j ≤ k`, partitions of `j + k` into exactly `k` parts are counted by `p(j)`. -/
theorem card_exactly (j k : ℕ) (hjk : j ≤ k) :
    (univ.filter (fun p : Nat.Partition (j + k) => p.parts.card = k)).card =
      Fintype.card (Nat.Partition j) := by
  rw [← card_univ (α := Nat.Partition j)]
  refine card_bij' (fun p hp => down p (mem_filter.mp hp).2) (fun q _ => up hjk q) ?_ ?_ ?_ ?_
  · intro p hp; exact mem_univ _
  · intro q _; exact mem_filter.mpr ⟨mem_univ _, up_card hjk q⟩
  · intro p hp; exact up_down hjk p (mem_filter.mp hp).2
  · intro q _; exact down_up hjk q

/-- Same count with the total written as `N`. -/
theorem card_exactly' (N k : ℕ) (hk : k ≤ N) (h : N - k ≤ k) :
    (univ.filter (fun p : Nat.Partition N => p.parts.card = k)).card =
      Fintype.card (Nat.Partition (N - k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + k := ⟨N - k, by omega⟩
  have hj : j + k - k = j := by omega
  rw [hj] at h ⊢
  exact card_exactly j k h

/-- The partitions of `2n` with at least `n + 2` parts are counted by `∑_{j < n-1} p(j)`,
that is `A000070(n-2)`. -/
theorem card_many_parts (n : ℕ) :
    (univ.filter (fun p : Nat.Partition (2 * n) => n + 2 ≤ p.parts.card)).card =
      ∑ j ∈ range (n - 1), Fintype.card (Nat.Partition j) := by
  set S := univ.filter (fun p : Nat.Partition (2 * n) => n + 2 ≤ p.parts.card)
  have hmaps : ∀ p ∈ S, p.parts.card ∈ Icc (n + 2) (2 * n) := by
    intro p hp
    have h1 := (mem_filter.mp hp).2
    have h2 : p.parts.card ≤ 2 * n := by
      have := card_le_sum p.parts (fun i hi => p.parts_pos hi); rwa [p.parts_sum] at this
    exact mem_Icc.mpr ⟨h1, h2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ k ∈ Icc (n + 2) (2 * n),
      (S.filter (fun p => p.parts.card = k)).card = Fintype.card (Nat.Partition (2 * n - k)) := by
    intro k hk
    rw [mem_Icc] at hk
    have : S.filter (fun p => p.parts.card = k) =
        univ.filter (fun p : Nat.Partition (2 * n) => p.parts.card = k) := by
      ext p
      simp only [S, mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by omega, h⟩
    rw [this]
    exact card_exactly' (2 * n) k hk.2 (by omega)
  rw [sum_congr rfl hfib]
  refine sum_nbij' (fun k => 2 * n - k) (fun j => 2 * n - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_Icc, mem_range] at hk ⊢
    omega
  · intro j hj
    simp only [mem_Icc, mem_range] at hj ⊢
    omega
  · intro k hk
    simp only [mem_Icc] at hk
    omega
  · intro j hj
    simp only [mem_range] at hj
    omega
  · intro k _
    rfl

end GraphicalPartitionsFormula
