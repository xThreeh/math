import ForciblyBiconnected.Counting

/-!
# The proportion of forcibly biconnected partitions is not monotone

Let `F n` be the number of forcibly connected partitions of `2n` and `F2 n` the number of forcibly
biconnected ones. The kernel of Lean checks that `F 8 = 33`, `F2 8 = 4`, `F 9 = 54` and `F2 9 = 7`,
so `F2 n / F n` goes up from `4/33` to `7/54`.
-/

namespace Forcibly

theorem lists16 : (∀ w ∈ lists 16 16 16, w.Pairwise (· ≥ ·) ∧ (∀ x ∈ w, 0 < x) ∧ w.sum = 16) ∧
    (lists 16 16 16).Nodup := by decide +kernel

theorem lists18 : (∀ w ∈ lists 18 18 18, w.Pairwise (· ≥ ·) ∧ (∀ x ∈ w, 0 < x) ∧ w.sum = 18) ∧
    (lists 18 18 18).Nodup := by decide +kernel

theorem F_eight : F 8 = 33 :=
  (F_eq 8 (by norm_num) lists16.1 lists16.2).trans (by decide +kernel)

theorem F2_eight : F2 8 = 4 :=
  (F2_eq 8 (by norm_num) lists16.1 lists16.2).trans (by decide +kernel)

theorem F_nine : F 9 = 54 :=
  (F_eq 9 (by norm_num) lists18.1 lists18.2).trans (by decide +kernel)

theorem F2_nine : F2 9 = 7 :=
  (F2_eq 9 (by norm_num) lists18.1 lists18.2).trans (by decide +kernel)

/-- The proportion goes up from `4/33` to `7/54`. -/
theorem ratio_up : (F2 8 : ℚ) / F 8 < (F2 9 : ℚ) / F 9 := by
  rw [F_eight, F2_eight, F_nine, F2_nine]
  norm_num

/-- The proportion of forcibly biconnected partitions among the forcibly connected ones is not
monotone decreasing. -/
theorem not_antitone : ¬ Antitone fun n : ℕ => (F2 n : ℚ) / F n := fun h =>
  absurd (h (show 8 ≤ 9 by norm_num)) (not_le.2 ratio_up)

end Forcibly
