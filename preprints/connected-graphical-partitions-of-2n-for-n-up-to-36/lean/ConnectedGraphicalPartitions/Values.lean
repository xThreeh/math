import ConnectedGraphicalPartitions.Inequalities
import ConnectedGraphicalPartitions.Table
import PartitionLists.Lists

/-!
# The values of the table

`count n` is the number of connected graphical partitions of `2n` for `n ≥ 1` (`card_eq_count`). If the program
`check 36` returns `true`, the table of the paper is right for `1 ≤ n ≤ 36` (`values`). The compiled program
`partition_values` runs `check 36`.
-/

open Finset

namespace ConnectedGraphicalPartitions

theorem erdosGallai_iff {N : ℕ} (p : Nat.Partition N) :
    ErdosGallai p ↔ PartitionLists.ineqs 0 (PartitionLists.toList p) = true := by
  rw [PartitionLists.ineqs_iff, ErdosGallai, PartitionLists.toList, Multiset.length_sort]
  rfl

open Classical in
/-- The number of connected graphical partitions of `2n` is `count n`. -/
theorem card_eq_count {n : ℕ} (hn : 1 ≤ n) :
    (univ.filter fun p : Nat.Partition (2 * n) => ConnGraphical p).card = count n := by
  rw [card_connGraphical hn, count]
  apply PartitionLists.card_filter
  intro p
  rw [Bool.and_eq_true, decide_eq_true_iff, ← erdosGallai_iff, PartitionLists.toList, Multiset.length_sort]

open Classical in
/-- **The table.** If `check 36` returns `true`, the number of connected graphical partitions of `2n` is the value of the
table for `1 ≤ n ≤ 36`. -/
theorem values (h : check 36 = true) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 36) :
    (univ.filter fun p : Nat.Partition (2 * n) => ConnGraphical p).card = table.getD n 0 := by
  rw [card_eq_count h1]
  rw [check, List.all_eq_true] at h
  have := h (n - 1) (by simp; omega)
  rw [show n - 1 + 1 = n by omega] at this
  exact beq_iff_eq.1 this

end ConnectedGraphicalPartitions
