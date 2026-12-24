import Mathlib
import Mathlib.Combinatorics.SimpleGraph.Circulant

open Finset SimpleGraph

namespace LoopGraphs

open Classical in
/-- The degree of `v` in the graph `G` with loops at the vertices of `L`. -/
noncomputable def ldeg {V : Type} (G : SimpleGraph V) (L : Set V) (v : V) : ℕ :=
  (G.neighborSet v).ncard + if v ∈ L then 2 else 0

/-- The parts of `p` are the degrees of a graph with at most one loop at each vertex. -/
def LoopGraphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ (G : SimpleGraph (Fin p.parts.card)) (L : Set (Fin p.parts.card)),
    (univ : Finset (Fin p.parts.card)).val.map (ldeg G L) = p.parts

/-- The parts of `p` are the degrees of a connected graph with at most one loop at each vertex. -/
def ConnLoopGraphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∃ (G : SimpleGraph (Fin p.parts.card)) (L : Set (Fin p.parts.card)),
    (univ : Finset (Fin p.parts.card)).val.map (ldeg G L) = p.parts ∧ G.Connected

/-- For `n ≥ 1`, a partition of `2n` that is realized by a graph with loops is realized by a
connected one if and only if it has at most `n + 1` parts and is not `2 + 2`. -/
theorem connLoopGraphical_iff {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (2 * n))
    (hp : LoopGraphical p) :
    ConnLoopGraphical p ↔ p.parts.card ≤ n + 1 ∧ p.parts ≠ {2, 2} := by
  sorry

open Classical in
/-- For `n ≥ 3`, all but `p(0) + p(1) + ... + p(n-2)` of the partitions of `2n` that are realized by
a graph with loops are realized by a connected one. -/
theorem card_loopGraphical (n : ℕ) (hn : 3 ≤ n) :
    (univ.filter fun p : Nat.Partition (2 * n) => LoopGraphical p).card =
      (univ.filter fun p : Nat.Partition (2 * n) => ConnLoopGraphical p).card +
        ∑ j ∈ range (n - 1), Fintype.card (Nat.Partition j) := by
  sorry

end LoopGraphs
