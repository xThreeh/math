import LoopGraphs.Loops
import DegreesWithLoops.Values
import ConnectedGraphicalPartitions.Inequalities
import LoopGraphs.Table

/-!
# The values of the table

A graph with loops is a simple graph with a set of vertices that carry a loop (`LoopGraphical`), or a symmetric
relation (`DegreesWithLoops.Realizable`); the two say the same (`loopGraphical_iff`). With the theorem of Cairns and
Mendan and `connLoopGraphical_iff`, `count n` is the number of partitions of `2n` that are the degrees of a connected
graph with at most one loop at each vertex, for `n ≥ 1` (`card_eq_count`). If the program `check 36` returns `true`, the
table of the paper is right for `1 ≤ n ≤ 36` (`values`). The compiled program `partition_values` runs `check`.
-/

open Finset SimpleGraph

namespace LoopGraphs

section
variable {V : Type} [Fintype V]

attribute [local instance 10000] Classical.propDecidable

theorem ncard_neighborSet (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).ncard = ∑ y, if G.Adj v y then 1 else 0 := by
  rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp

theorem deg_of_graph (G : SimpleGraph V) (L : Set V) (v : V) :
    DegreesWithLoops.deg (fun x y => G.Adj x y ∨ (x = y ∧ x ∈ L)) v = ldeg G L v := by
  rw [DegreesWithLoops.deg, ldeg, ncard_neighborSet]
  have h : ∀ y, (if G.Adj v y ∨ (v = y ∧ v ∈ L) then 1 else 0) =
      (if G.Adj v y then 1 else 0) + if y = v ∧ v ∈ L then 1 else 0 := by
    intro y
    by_cases hy : y = v
    · subst hy; simp
    · have : v ≠ y := Ne.symm hy
      simp [hy, this]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_add_distrib]
  by_cases hv : v ∈ L
  · simp [hv, Finset.sum_ite_eq'] <;> omega
  · simp [hv]

theorem ldeg_of_rel (A : V → V → Prop) (hA : ∀ x y, A x y → A y x) (v : V) :
    ldeg (SimpleGraph.fromRel A) {x | A x x} v = DegreesWithLoops.deg A v := by
  rw [DegreesWithLoops.deg, ldeg, ncard_neighborSet]
  have h : ∀ y, (if A v y then 1 else 0) =
      (if (SimpleGraph.fromRel A).Adj v y then 1 else 0) + if y = v ∧ A v v then 1 else 0 := by
    intro y
    by_cases hy : y = v
    · subst hy; simp
    · have : v ≠ y := Ne.symm hy
      by_cases h1 : A v y
      · simp [hy, this, h1]
      · have h2 : ¬ A y v := fun h => h1 (hA y v h)
        simp [hy, this, h1, h2]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_add_distrib]
  by_cases hv : A v v
  · simp [hv, Finset.sum_ite_eq'] <;> omega
  · simp [hv]

end

/-- The two definitions of a graph with at most one loop at each vertex give the same partitions. -/
theorem loopGraphical_iff {N : ℕ} (p : Nat.Partition N) : LoopGraphical p ↔ DegreesWithLoops.LoopGraphical p := by
  classical
  have hmap := ConnectedGraphicalPartitions.map_part p
  constructor
  · rintro ⟨G, L, hG⟩
    obtain ⟨e, he⟩ := ConnectedGraphicalPartitions.exists_perm (hmap.trans hG.symm)
    refine ⟨fun x y => (G.comap e).Adj x y ∨ (x = y ∧ x ∈ e ⁻¹' L), fun x y h => ?_, fun v => ?_⟩
    · rcases h with h | ⟨rfl, h⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨rfl, h⟩
    · rw [deg_of_graph]
      change _ = ConnectedGraphicalPartitions.part p v
      rw [← he v, ldeg, ldeg]
      congr 1
      · have : (G.comap e).neighborSet v = e ⁻¹' G.neighborSet (e v) := by ext; simp
        rw [this, ← Equiv.image_symm_eq_preimage, Set.ncard_image_of_injective _ e.symm.injective]
  · rintro ⟨A, hA, hd⟩
    exact ⟨SimpleGraph.fromRel A, {x | A x x},
      (Multiset.map_congr rfl fun v _ => (ldeg_of_rel A hA v).trans (hd v)).trans hmap⟩

theorem toList_eq_iff {N : ℕ} (p : Nat.Partition N) : PartitionLists.toList p = [2, 2] ↔ p.parts = {2, 2} := by
  constructor
  · intro h
    rw [← PartitionLists.coe_toList, h]
    rfl
  · intro h
    have hs := (PartitionLists.isPart_toList p).1
    refine List.Perm.eq_of_sortedGE hs.sortedGE (by simp [List.sortedGE_iff_pairwise]) ?_
    rw [← Multiset.coe_eq_coe, PartitionLists.coe_toList, h]
    rfl

open Classical in
/-- The number of partitions of `2n` that are the degrees of a connected graph with at most one loop at each vertex
is `count n`, for `n ≥ 1`. -/
theorem card_eq_count {n : ℕ} (hn : 1 ≤ n) :
    (univ.filter fun p : Nat.Partition (2 * n) => ConnLoopGraphical p).card = count n := by
  rw [count]
  apply PartitionLists.card_filter
  intro p
  have hl : LoopGraphical p ↔ PartitionLists.ineqs 2 (PartitionLists.toList p) = true := by
    rw [loopGraphical_iff, DegreesWithLoops.loopGraphical_iff (even_two_mul n)]
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, bne_iff_ne, ne_eq, toList_eq_iff, ← hl,
    PartitionLists.toList, Multiset.length_sort]
  constructor
  · intro h
    have hg : LoopGraphical p := by
      obtain ⟨G, L, hG, -⟩ := h
      exact ⟨G, L, hG⟩
    exact ⟨(connLoopGraphical_iff hn p hg).1 h, hg⟩
  · rintro ⟨h, hg⟩
    exact (connLoopGraphical_iff hn p hg).2 h

open Classical in
/-- **The table.** If `check 36` returns `true`, the number of partitions of `2n` that are the degrees of a connected
graph with at most one loop at each vertex is the value of the table for `1 ≤ n ≤ 36`. -/
theorem values (h : check 36 = true) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 36) :
    (univ.filter fun p : Nat.Partition (2 * n) => ConnLoopGraphical p).card = table.getD n 0 := by
  rw [card_eq_count h1]
  rw [check, List.all_eq_true] at h
  have := h (n - 1) (by simp; omega)
  rw [show n - 1 + 1 = n by omega] at this
  exact beq_iff_eq.1 this

end LoopGraphs
