import GraphicalPartitionsFormula.Checker

/-!
# The table of the number of graphical partitions of `2n`

If `check i` returns `true` for the 29 moduli, the number of graphical partitions of `2n` is the value of the table
for `1 ≤ n ≤ 860` (`values`). The numbers agree modulo each prime of `moduli`, so modulo their product, which is
larger than `2^1720`; both numbers are smaller than `2^1720`.
-/

open Finset PartitionLists

namespace GraphicalPartitionsFormula

open Kohnert

theorem geom (m : ℕ) : ∀ k ≤ m + 1, ∑ i ∈ range k, 2 ^ (m - i) + 2 ^ (m + 1 - k) ≤ 2 ^ (m + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    rw [sum_range_succ]
    have e : m + 1 - k = (m - k) + 1 := by omega
    rw [e, pow_succ] at h
    rw [show m + 1 - (k + 1) = m - k by omega]
    omega

theorem length_gen_le (m : ℕ) : ∀ t, (gen m t).length ≤ 2 ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro t
  cases m with
  | zero => simp [gen]
  | succ m =>
    rw [gen, List.length_flatMap]
    simp only [List.length_map]
    rw [Durfee.lsum_range]
    calc ∑ i ∈ range (min (m + 1) t), (gen (m - i) (i + 1)).length
        ≤ ∑ i ∈ range (min (m + 1) t), 2 ^ (m - i) := sum_le_sum fun i hi => ih _ (by omega) _
      _ ≤ ∑ i ∈ range (m + 1), 2 ^ (m - i) := sum_le_sum_of_subset (range_subset_range.2 (min_le_left _ _))
      _ ≤ 2 ^ (m + 1) := by have := geom m (m + 1) le_rfl; rw [Nat.sub_self, pow_zero] at this; omega

theorem g_le (n : ℕ) : g n ≤ 2 ^ (2 * n) := by
  classical
  rw [g_eq]
  exact (card_filter_le _ _).trans ((List.toFinset_card_le _).trans (length_gen_le _ _))

theorem moduli_length : moduli.length = 29 := by decide +kernel

theorem moduli_coprime : moduli.Pairwise Nat.Coprime := by decide +kernel

theorem moduli_prod : 2 ^ 1720 < moduli.prod := by decide +kernel

theorem moduli_gt : ∀ p ∈ moduli, 1 < p := by decide +kernel

theorem table_length : table.length = 861 := by decide +kernel

/-- **The table.** If `check i` returns `true` for `i < 29`, the number of graphical partitions of `2n` is the value of
the table for `1 ≤ n ≤ 860`. -/
theorem values (h : ∀ i < 29, check i = true) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 860) : g n = table.getD n 0 := by
  have hc : ∀ i < 29, (∀ x ∈ table, x >>> 1720 = 0) ∧
      ∀ t < W / 2, (run (moduli.getD i 0)).getD (t + 1) 0 = table.getD (t + 1) 0 % moduli.getD i 0 := by
    intro i hi
    have := h i hi
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at this
    exact this
  have hmod : ∀ i < 29, g n % moduli.getD i 0 = table.getD n 0 % moduli.getD i 0 := by
    intro i hi
    have hp : 1 < moduli.getD i 0 := moduli_gt _ (by
      rw [List.getD_eq_getElem _ _ (by rw [moduli_length]; exact hi)]
      exact List.getElem_mem _)
    have := (hc i hi).2 (n - 1) (by unfold W; omega)
    rw [show n - 1 + 1 = n by omega] at this
    rw [← run_eq_g _ hp n h1 h2, this]
  have hlt : ∀ x ∈ table, x < 2 ^ 1720 := by
    intro x hx
    have := (hc 0 (by omega)).1 x hx
    rw [Nat.shiftRight_eq_div_pow] at this
    by_contra hc'
    push_neg at hc'
    have := Nat.div_pos hc' (by positivity)
    omega
  have hM : g n ≡ table.getD n 0 [MOD moduli.prod] := (Nat.modEq_list_prod_iff moduli_coprime).2 fun i => by
    have := hmod i (lt_of_lt_of_eq i.2 moduli_length)
    rw [List.getD_eq_getElem _ _ i.2] at this
    exact this
  have hg : g n < moduli.prod :=
    lt_of_le_of_lt ((g_le n).trans (Nat.pow_le_pow_right (by norm_num) (by omega))) moduli_prod
  have ht : table.getD n 0 < moduli.prod := by
    rw [List.getD_eq_getElem _ _ (by rw [table_length]; omega)]
    exact (hlt _ (List.getElem_mem _)).trans moduli_prod
  rw [Nat.ModEq, Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt ht] at hM
  exact hM

end GraphicalPartitionsFormula
