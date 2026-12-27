import Mathlib

open Finset SimpleGraph

namespace ForcedSplits

/-- The multiset of the degrees of a finite graph. -/
noncomputable def degs {V : Type} [Fintype V] (G : SimpleGraph V) : Multiset ℕ :=
  (univ : Finset V).val.map fun v => (G.neighborSet v).ncard

/-- `s` is the multiset of the degrees of a simple graph. -/
def Graphical (s : Multiset ℕ) : Prop := ∃ (k : ℕ) (G : SimpleGraph (Fin k)), degs G = s

/-- Every simple graph with degrees `s` is connected. -/
def ForciblyConnected (s : Multiset ℕ) : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin k)), degs G = s → G.Connected

/-- A nonempty multiset is forcibly connected if and only if it is not the sum of two nonempty
graphical multisets. -/
theorem forciblyConnected_iff {s : Multiset ℕ} (hs : s ≠ 0) :
    ForciblyConnected s ↔ ¬ ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ a + b = s ∧ Graphical a ∧ Graphical b := by
  sorry

/-- One of the two lists of a split has at least two elements and leaves room for a vertex of degree `m` and its
neighbors in the other one. -/
theorem exists_small_split {s : Multiset ℕ} (h0 : 0 ∉ s) {m : ℕ} (hm : m ∈ s)
    (h : ¬ ForciblyConnected s) :
    ∃ a b, b ≠ 0 ∧ a + b = s ∧ Graphical a ∧ Graphical b ∧ 2 ≤ a.card ∧ a.card + m + 1 ≤ s.card := by
  sorry

/-- Positive degrees with an element `m` and at most `m + 2` elements are forcibly connected. -/
theorem forciblyConnected_of_card_le {s : Multiset ℕ} (h0 : 0 ∉ s) {m : ℕ} (hm : m ∈ s)
    (hc : s.card ≤ m + 2) : ForciblyConnected s := by
  sorry

end ForcedSplits
