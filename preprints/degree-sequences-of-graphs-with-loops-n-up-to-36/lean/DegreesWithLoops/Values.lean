import DegreesWithLoops.Criterion
import DegreesWithLoops.Table
import PartitionLists.Lists

/-!
# The values of the table

A partition is loop-graphical if a graph with at most one loop at each vertex has its parts as degrees, the part with
index `i` (largest first) at the vertex `i`. `count n` is the number of partitions of `2n` that are not
loop-graphical (`card_eq_count`). If the program `check 37` returns `true`, the table of the paper is right for
`0 ≤ n ≤ 36` (`values`). The compiled program `partition_values` runs `check 37`.
-/

open Finset

namespace DegreesWithLoops

/-- The parts of `p` are the degrees of a graph with at most one loop at each vertex, the part with index `i`
(largest first) at the vertex `i`. -/
def LoopGraphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  Realizable p.parts.card fun i => (p.parts.sort (· ≥ ·)).getD i 0

theorem rowLen_ofRowLens' {w : List ℕ} (hw : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x) (i : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen i = w.getD i 0 := by
  by_cases hi : i < w.length
  · rw [YoungDiagram.rowLen_ofRowLens (i := ⟨i, hi⟩), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    change _ = 0
    by_contra h
    have : (i, 0) ∈ YoungDiagram.ofRowLens w hw := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    rw [YoungDiagram.mem_ofRowLens] at this
    exact hi this.1

theorem loopGraphical_iff {N : ℕ} (hN : Even N) (p : Nat.Partition N) :
    LoopGraphical p ↔ PartitionLists.ineqs 2 (PartitionLists.toList p) = true := by
  have hw : (PartitionLists.toList p).SortedGE := (PartitionLists.isPart_toList p).1.sortedGE
  have hpos : ∀ x ∈ PartitionLists.toList p, 0 < x := fun x hx => ((PartitionLists.isPart_toList p).2.1 x hx).1
  set μ := YoungDiagram.ofRowLens _ hw
  have hrow : μ.rowLen = fun i => (PartitionLists.toList p).getD i 0 := funext (rowLen_ofRowLens' hw hpos)
  have hlen : (PartitionLists.toList p).length = p.parts.card := Multiset.length_sort _
  have hcol : μ.colLen 0 = p.parts.card := by
    rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens hpos, hlen]
  have hcard : μ.card = N := by
    rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hpos]
    exact (PartitionLists.isPart_toList p).2.2
  have := cairns_mendan μ (hcard ▸ hN)
  rw [hcol, hrow] at this
  rw [LoopGraphical, PartitionLists.ineqs_iff, hlen]
  refine this.trans (forall_congr' fun k => imp_congr_right fun hk => imp_congr_right fun _ => ?_)
  rw [show k - 1 + 2 = k + 1 by omega]

open Classical in
/-- The number of partitions of `2n` that are not loop-graphical is `count n`. -/
theorem card_eq_count (n : ℕ) :
    (univ.filter fun p : Nat.Partition (2 * n) => ¬ LoopGraphical p).card = count n := by
  rw [count]
  apply PartitionLists.card_filter
  intro p
  rw [loopGraphical_iff (even_two_mul n), Bool.not_eq_true']
  simp

open Classical in
/-- **The table.** If `check 37` returns `true`, the number of partitions of `2n` that are not loop-graphical is the
value of the table for `0 ≤ n ≤ 36`. -/
theorem values (h : check 37 = true) {n : ℕ} (h2 : n ≤ 36) :
    (univ.filter fun p : Nat.Partition (2 * n) => ¬ LoopGraphical p).card = table.getD n 0 := by
  rw [card_eq_count]
  rw [check, List.all_eq_true] at h
  exact beq_iff_eq.1 (h n (by simp; omega))

end DegreesWithLoops
