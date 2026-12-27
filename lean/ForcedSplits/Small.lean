import ForcedSplits.Splits

/-!
# The size of the parts

If a graphical list of positive degrees is not forcibly connected, one of the two lists of a split has at least
two elements and leaves room for a vertex of largest degree and its neighbors in the other one.
-/

open Finset SimpleGraph

namespace ForcedSplits

/-- A graph with a vertex of degree `m` has at least `m + 1` vertices. -/
theorem card_of_mem {s : Multiset ℕ} (hs : Graphical s) {m : ℕ} (hm : m ∈ s) : m + 1 ≤ s.card := by
  obtain ⟨k, G, rfl⟩ := hs
  obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hm
  have h1 : (insert v (G.neighborSet v)).ncard = (G.neighborSet v).ncard + 1 :=
    Set.ncard_insert_of_notMem (by simp) (Set.toFinite _)
  have h2 := Set.ncard_le_card (insert v (G.neighborSet v))
  simpa [degs, h1] using h2

theorem two_le_card {s : Multiset ℕ} (hs : Graphical s) (h0 : 0 ∉ s) (hne : s ≠ 0) : 2 ≤ s.card := by
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
  have h1 := card_of_mem hs hp
  have h2 : p ≠ 0 := fun h => h0 (h ▸ hp)
  omega

/-- If positive degrees with an element `m` are not forcibly connected, there is a split in which the first
part has at least `2` elements and at most `k - m - 1`, where `k` is the number of degrees. -/
theorem exists_small_split {s : Multiset ℕ} (h0 : 0 ∉ s) {m : ℕ} (hm : m ∈ s)
    (h : ¬ ForciblyConnected s) :
    ∃ a b, b ≠ 0 ∧ a + b = s ∧ Graphical a ∧ Graphical b ∧ 2 ≤ a.card ∧ a.card + m + 1 ≤ s.card := by
  have hs : s ≠ 0 := fun h => by simp [h] at hm
  rw [forciblyConnected_iff hs, not_not] at h
  obtain ⟨a, b, ha, hb, rfl, ga, gb⟩ := h
  rw [Multiset.mem_add, not_or] at h0
  have ca := two_le_card ga h0.1 ha
  have cb := two_le_card gb h0.2 hb
  rcases Multiset.mem_add.1 hm with hm | hm
  · have := card_of_mem ga hm
    exact ⟨b, a, ha, add_comm _ _, gb, ga, cb, by rw [Multiset.card_add]; omega⟩
  · have := card_of_mem gb hm
    exact ⟨a, b, hb, rfl, ga, gb, ca, by rw [Multiset.card_add]; omega⟩

/-- Positive degrees with an element `m` and at most `m + 2` elements are forcibly connected. -/
theorem forciblyConnected_of_card_le {s : Multiset ℕ} (h0 : 0 ∉ s) {m : ℕ} (hm : m ∈ s)
    (hc : s.card ≤ m + 2) : ForciblyConnected s := by
  by_contra h
  obtain ⟨a, b, -, -, -, -, h1, h2⟩ := exists_small_split h0 hm h
  omega

end ForcedSplits
