/-
Copyright (c) 2026 Franco Ceballos Rastello. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franco Ceballos Rastello
-/
import ForciblyConnectedOrder.NearTight

/-!
# The last third of Wang's seventh conjecture

Let `f n j` be the number of forcibly connected partitions of `2 n` whose largest part is `n - j`.
When `3 j ≤ n` such a partition is forcibly connected exactly when it is nearly tight
(`forced_iff_of_large`). Adding 1 to the largest part and a new part 1 then gives
`f n j = f (n + 1) j` (`largest_stable`), and for `3 (j + 1) ≤ n` the count falls strictly when the
largest part grows from `n - j - 1` to `n - j` (`conjecture_seven_end`).
-/

open Finset

namespace Forcibly

/-! ### Sizes -/

theorem size_ge (μ : YoungDiagram) (p : ℕ) (hp : p ≤ μ.colLen 1) :
    ∑ i ∈ range p, μ.rowLen i + 2 * (μ.colLen 1 - p) + (μ.colLen 0 - μ.colLen 1) ≤ μ.card := by
  have h10 := μ.colLen_anti 0 1 (by omega)
  have e : μ.colLen 0 = p + ((μ.colLen 1 - p) + (μ.colLen 0 - μ.colLen 1)) := by omega
  rw [card_eq_sum μ _ e.le, sum_range_add, sum_range_add]
  have h1 : ∑ i ∈ range (μ.colLen 1 - p), 2 ≤ ∑ i ∈ range (μ.colLen 1 - p), μ.rowLen (p + i) :=
    sum_le_sum fun i hi => (row_col μ (p + i) 1).2 (by have := mem_range.1 hi; omega)
  have h2 : ∑ i ∈ range (μ.colLen 0 - μ.colLen 1), 1 ≤
      ∑ i ∈ range (μ.colLen 0 - μ.colLen 1), μ.rowLen (p + ((μ.colLen 1 - p) + i)) :=
    sum_le_sum fun i hi => (row_col μ _ 0).2 (by have := mem_range.1 hi; omega)
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at h1 h2
  omega

theorem size_one {μ : YoungDiagram} (h : 1 ≤ μ.colLen 1) :
    μ.rowLen 0 + μ.colLen 0 + μ.colLen 1 ≤ μ.card + 2 := by
  have h1 := size_ge μ 1 h
  have h10 := μ.colLen_anti 0 1 (by omega)
  rw [sum_range_one] at h1
  omega

theorem size_two {μ : YoungDiagram} (h : 2 ≤ μ.colLen 1) :
    μ.rowLen 0 + μ.rowLen 1 + μ.colLen 0 + μ.colLen 1 ≤ μ.card + 4 := by
  have h1 := size_ge μ 2 h
  have h10 := μ.colLen_anti 0 1 (by omega)
  rw [sum_range_succ, sum_range_one] at h1
  omega

/-- `2 n` with largest part `n - j`, `3 j ≤ n`: forcibly connected means nearly tight. -/
theorem forced_iff_of_large {μ : YoungDiagram} {n j : ℕ} (hn : 1 ≤ n) (hj : 3 * j ≤ n)
    (hc : μ.card = 2 * n) (hr : μ.rowLen 0 + j = n) : ForciblyConnected μ ↔ TypeII μ := by
  refine ⟨fun hf => ?_, forced_of_typeII⟩
  by_contra h
  have h0 := colLen_pos_of_card (d := μ) (by omega)
  have h1 : 2 ≤ slack μ 0 := by
    by_contra hs
    exact h ⟨0, YoungDiagram.mem_iff_lt_colLen.2 h0, by omega⟩
  rw [slack_zero] at h1
  refine h (typeII_of_forced (hc ▸ even_two_mul n) ?_ hf)
  by_cases h2 : 1 ≤ μ.colLen 1
  · have := size_one h2
    omega
  · omega

open Classical in
/-- Forcibly connected partitions of `2 n` with largest part `n - j`. -/
noncomputable def FLarge (n j : ℕ) : Finset YoungDiagram :=
  (GP n).filter fun μ => μ.rowLen 0 + j = n ∧ ForciblyConnected μ

theorem mem_FLarge {n j : ℕ} (hn : 1 ≤ n) (hj : 3 * j ≤ n) {μ : YoungDiagram} :
    μ ∈ FLarge n j ↔ μ.card = 2 * n ∧ (∀ i, (i, i) ∈ μ → 0 ≤ slack μ i) ∧ μ.rowLen 0 + j = n ∧
      TypeII μ := by
  classical
  rw [FLarge, mem_filter, mem_GP]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, slack_of_graphical h2, h3, (forced_iff_of_large hn hj h1 h3).1 h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, (nashWilliams μ (h1 ▸ even_two_mul n)).2 h2⟩, h3, forced_of_typeII h4⟩

theorem col_eq {μ : YoungDiagram} {k m : ℕ} (h : ∀ i, k < μ.rowLen i ↔ i < m) : μ.colLen k = m := by
  have a1 := (row_col μ (μ.colLen k) k).symm.trans (h _)
  have a2 := (row_col μ m k).symm.trans (h _)
  omega

/-! ### One more in the largest part, one more part equal to 1 -/

def upRow (μ : YoungDiagram) (i : ℕ) : ℕ :=
  if i = 0 then μ.rowLen 0 + 1 else if i < μ.colLen 0 then μ.rowLen i
  else if i = μ.colLen 0 then 1 else 0

theorem upRow_anti (μ : YoungDiagram) : Antitone (upRow μ) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have e1 := μ.rowLen_anti i (i + 1) (by omega)
  have e2 := row_col μ i 0
  unfold upRow
  split_ifs <;> first | omega | (subst_vars; simp at * <;> omega)

def up (μ : YoungDiagram) : YoungDiagram := ofRows (upRow μ) (upRow_anti μ) (μ.colLen 0 + 1)

theorem rowLen_up (μ : YoungDiagram) (i : ℕ) : (up μ).rowLen i = upRow μ i :=
  rowLen_ofRows _ _ _ (fun i hi => by unfold upRow; split_ifs <;> omega) i

section up
variable {μ : YoungDiagram} (h0 : 0 < μ.colLen 0)
include h0

theorem colLen_up_zero : (up μ).colLen 0 = μ.colLen 0 + 1 := by
  refine col_eq fun i => ?_
  have := row_col μ i 0
  rw [rowLen_up, upRow]
  split_ifs <;> omega

theorem colLen_up {k : ℕ} (hk : k ≠ 0) (hr : k < μ.rowLen 0) : (up μ).colLen k = μ.colLen k := by
  refine col_eq fun i => ?_
  have h1 := row_col μ i k
  have h2 := row_col μ 0 k
  have h3 := μ.colLen_anti 0 k (Nat.zero_le _)
  rw [rowLen_up, upRow]
  split_ifs with h4 <;> omega

theorem card_up : (up μ).card = μ.card + 2 := by
  rw [card_eq_sum _ _ (colLen_up_zero h0).le, card_eq_sum μ _ le_rfl, sum_range_succ]
  have e : ∑ i ∈ range (μ.colLen 0), (up μ).rowLen i =
      ∑ i ∈ range (μ.colLen 0), (μ.rowLen i + if i = 0 then 1 else 0) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [rowLen_up, upRow]
    split_ifs with h
    · rw [h]
    · rfl
  rw [e, sum_add_distrib, sum_ite_eq', if_pos (mem_range.2 h0), rowLen_up, upRow,
    if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem diag_up (i : ℕ) : (i, i) ∈ up μ ↔ (i, i) ∈ μ := by
  have h1 := row_col μ 0 0
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_up, upRow]
  have h2 := row_col μ i i
  have h3 := μ.colLen_anti 0 i (Nat.zero_le _)
  split_ifs with h4 <;> first | omega | (subst h4; omega)

theorem slack_up {i : ℕ} (hi : (i, i) ∈ μ) : slack (up μ) i = slack μ i := by
  have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hi
  have h2 := μ.rowLen_anti 0 i (Nat.zero_le _)
  refine sum_congr rfl fun k hk => ?_
  have h3 := mem_range.1 hk
  rw [rowLen_up, upRow]
  by_cases h4 : k = 0
  · subst h4
    rw [colLen_up_zero h0, if_pos rfl]
    push_cast; ring
  · have h5 := YoungDiagram.mem_iff_lt_colLen.1 (diag_mono hi (by omega : k ≤ i))
    have h6 := μ.colLen_anti 0 k (Nat.zero_le _)
    rw [colLen_up h0 h4 (by omega), if_neg h4, if_pos (by omega)]

theorem up_mem {n j : ℕ} (hn : 1 ≤ n) (hj : 3 * j ≤ n) : up μ ∈ FLarge (n + 1) j ↔ μ ∈ FLarge n j := by
  rw [mem_FLarge hn hj, mem_FLarge (by omega) (by omega), card_up h0, rowLen_up, upRow, if_pos rfl]
  have e1 : (∀ i, (i, i) ∈ up μ → 0 ≤ slack (up μ) i) ↔ ∀ i, (i, i) ∈ μ → 0 ≤ slack μ i := by
    refine forall_congr' fun i => ?_
    rw [diag_up h0]
    exact imp_congr_right fun hi => by rw [slack_up h0 hi]
  have e2 : TypeII (up μ) ↔ TypeII μ := by
    refine exists_congr fun i => ?_
    rw [diag_up h0]
    exact and_congr_right fun hi => by rw [slack_up h0 hi]
  rw [e1, e2]
  constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by omega, b, by omega, d⟩

end up

theorem up_inj {μ ν : YoungDiagram} (h0 : 0 < μ.colLen 0) (h1 : 0 < ν.colLen 0) (h : up μ = up ν) :
    μ = ν := by
  have hk := colLen_up_zero h0
  rw [h, colLen_up_zero h1] at hk
  refine ext_row fun i => ?_
  have h2 := rowLen_up μ i
  rw [h, rowLen_up, upRow, upRow] at h2
  have z1 := row_zero_iff μ i
  have z2 := row_zero_iff ν i
  split_ifs at h2 with h3 <;> first | omega | (subst h3; omega)

/-- The inverse of `up`: a part equal to 1 and a largest part that is not repeated. -/
theorem exists_up {e : YoungDiagram} (h1 : e.colLen 1 < e.colLen 0) (h2 : e.rowLen 1 < e.rowLen 0)
    (h3 : 2 ≤ e.colLen 0) : ∃ μ : YoungDiagram, 0 < μ.colLen 0 ∧ up μ = e := by
  let f : ℕ → ℕ := fun i =>
    if i = 0 then e.rowLen 0 - 1 else if i + 1 < e.colLen 0 then e.rowLen i else 0
  have hf : Antitone f := by
    refine antitone_nat_of_succ_le fun i => ?_
    have e1 := e.rowLen_anti i (i + 1) (by omega)
    by_cases hi : i = 0
    · subst hi; simp only [f]; split_ifs <;> simp_all; omega
    · simp only [f, hi, Nat.succ_ne_zero, if_false]; split_ifs <;> omega
  have hrow : ∀ i, (ofRows f hf (e.colLen 0)).rowLen i = f i :=
    rowLen_ofRows _ _ _ fun i hi => by simp only [f]; split_ifs <;> omega
  have hr1 := (row_col e 1 0).2 (by omega)
  have hcol : (ofRows f hf (e.colLen 0)).colLen 0 = e.colLen 0 - 1 := by
    refine col_eq fun i => ?_
    have := row_col e i 0
    rw [hrow]
    simp only [f]
    split_ifs <;> omega
  refine ⟨ofRows f hf (e.colLen 0), by omega, ext_row fun i => ?_⟩
  rw [rowLen_up, upRow, hcol, hrow, hrow]
  have a1 := row_col e i 0
  have a2 := row_col e i 1
  simp only [f]
  split_ifs with h4 <;> first | omega | (subst h4; omega)

theorem pos_of_mem {n j : ℕ} (hn : 1 ≤ n) {μ : YoungDiagram} (h : μ ∈ FLarge n j) :
    0 < μ.colLen 0 := by
  classical
  exact colLen_pos_of_card (by have := (mem_GP.1 (mem_filter.1 h).1).1; omega)

/-- With `3 j ≤ n`, the count for largest part `n - j` does not depend on `n`. -/
theorem largest_stable {n j : ℕ} (hn : 1 ≤ n) (hj : 3 * j ≤ n) :
    (FLarge n j).card = (FLarge (n + 1) j).card := by
  refine card_nbij up (fun μ hμ => (up_mem (pos_of_mem hn hμ) hn hj).2 hμ)
    (fun μ hμ ν hν h => up_inj (pos_of_mem hn hμ) (pos_of_mem hn hν) h) fun e he => ?_
  have h0 := pos_of_mem (by omega) he
  obtain ⟨hc, hs, hr, -⟩ := (mem_FLarge (by omega) (by omega)).1 he
  have hs0 := hs 0 (YoungDiagram.mem_iff_lt_colLen.2 h0)
  rw [slack_zero] at hs0
  have hc1 : 1 ≤ e.colLen 1 := by have := row_col e 0 1; omega
  have hsz := size_one hc1
  have hlt : e.rowLen 1 < e.rowLen 0 := by
    by_contra hcon
    have h2 : 2 ≤ e.colLen 1 := by have := row_col e 1 1; omega
    have h3 := size_two h2
    have h4 := hs 1 (YoungDiagram.mem_iff_lt_colLen.2 (by omega))
    rw [show (1 : ℕ) = 0 + 1 from rfl, slack_succ, slack_zero, zero_add] at h4
    omega
  obtain ⟨μ, h1, rfl⟩ := exists_up (by omega) hlt (by omega)
  exact ⟨μ, (up_mem h1 hn hj).1 he, rfl⟩

/-! ### One more in the second part, one 1 turned into 2 -/

def shRow (μ : YoungDiagram) (i : ℕ) : ℕ :=
  if i = 1 then μ.rowLen 1 + 1 else if i = max (μ.colLen 1) 2 then 2 else μ.rowLen i

/-- What the operation needs. -/
def Ok (μ : YoungDiagram) : Prop :=
  1 ≤ μ.colLen 1 ∧ max (μ.colLen 1) 2 < μ.colLen 0 ∧ μ.rowLen 1 < μ.rowLen 0

theorem shRow_anti {μ : YoungDiagram} (h : Ok μ) : Antitone (shRow μ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine antitone_nat_of_succ_le fun i => ?_
  have e1 := μ.rowLen_anti i (i + 1) (by omega)
  have a1 := row_col μ i 1
  have a2 := row_col μ (i + 1) 1
  have a3 := row_col μ 1 0
  unfold shRow
  by_cases hi : i = 0
  · subst hi
    have h4 : ¬ 0 = max (μ.colLen 1) 2 := by omega
    simp only [zero_add, if_true, if_neg h4, zero_ne_one, if_false]
    omega
  by_cases hi : i = 1
  · subst hi; split_ifs <;> omega
  · split_ifs <;> omega

open Classical in
noncomputable def sh (μ : YoungDiagram) : YoungDiagram :=
  if h : Ok μ then ofRows (shRow μ) (shRow_anti h) (μ.colLen 0) else μ

section sh
variable {μ : YoungDiagram} (h : Ok μ)
include h

theorem rowLen_sh (i : ℕ) : (sh μ).rowLen i = shRow μ i := by
  rw [sh, dif_pos h]
  obtain ⟨h1, h2, h3⟩ := h
  refine rowLen_ofRows _ _ _ (fun i hi => ?_) i
  have := row_zero_iff μ i
  unfold shRow
  split_ifs <;> omega

theorem colLen_sh_zero : (sh μ).colLen 0 = μ.colLen 0 := by
  refine col_eq fun i => ?_
  rw [rowLen_sh h, shRow]
  obtain ⟨h1, h2, h3⟩ := h
  have := row_col μ i 0
  split_ifs <;> omega

theorem colLen_sh_one : (sh μ).colLen 1 = max (μ.colLen 1) 2 + 1 := by
  refine col_eq fun i => ?_
  rw [rowLen_sh h, shRow]
  obtain ⟨h1, h2, h3⟩ := h
  have a1 := row_col μ i 1
  have a2 := row_col μ 1 0
  split_ifs <;> omega

theorem colLen_sh {k : ℕ} (hk : 2 ≤ k) (hr : k < μ.rowLen 1) : (sh μ).colLen k = μ.colLen k := by
  refine col_eq fun i => ?_
  rw [rowLen_sh h, shRow]
  have a1 := row_col μ i k
  have a2 := row_col μ 1 k
  have a3 := μ.colLen_anti 1 k (by omega)
  split_ifs with h4 <;> omega

theorem card_sh : (sh μ).card = μ.card + 2 := by
  rw [card_eq_sum _ _ (colLen_sh_zero h).le, card_eq_sum μ _ le_rfl]
  have e : ∑ i ∈ range (μ.colLen 0), (sh μ).rowLen i = ∑ i ∈ range (μ.colLen 0),
      (μ.rowLen i + ((if i = 1 then 1 else 0) + if i = max (μ.colLen 1) 2 then 1 else 0)) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [rowLen_sh h, shRow]
    obtain ⟨h1, h2, h3⟩ := h
    have a1 := row_col μ i 1
    have a2 := row_col μ i 0
    split_ifs with h4 <;> first | omega | (subst h4; omega)
  obtain ⟨h1, h2, h3⟩ := h
  rw [e, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_range.2 h2),
    if_pos (mem_range.2 (by omega))]

theorem slack_sh_zero : slack (sh μ) 0 = slack μ 0 := by
  rw [slack_zero, slack_zero, colLen_sh_zero h, rowLen_sh h, shRow, if_neg (by omega),
    if_neg (by omega)]

/-- Inside the old square nothing changes. -/
theorem slack_sh {i : ℕ} (hi : (i, i) ∈ μ) : (i, i) ∈ sh μ ∧ slack (sh μ) i = slack μ i := by
  have b1 := YoungDiagram.mem_iff_lt_rowLen.1 hi
  have key : ∀ k, (k, k) ∈ μ → (k, k) ∈ sh μ ∧ ((sh μ).colLen k : ℤ) - (sh μ).rowLen k - 1 =
      (μ.colLen k : ℤ) - μ.rowLen k - 1 := by
    intro k hk
    have b2 := YoungDiagram.mem_iff_lt_rowLen.1 hk
    have b3 := row_col μ k 1
    rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_sh h, shRow]
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [colLen_sh_zero h, if_neg (by omega), if_neg (by omega)]
        exact ⟨b2, rfl⟩
      · obtain rfl : k = 1 := by omega
        rw [colLen_sh_one h, if_pos rfl]
        have : 2 ≤ μ.colLen 1 := by omega
        rw [max_eq_left this]
        exact ⟨by omega, by push_cast; ring⟩
    · have := μ.rowLen_anti 1 k (by omega)
      rw [colLen_sh h hk2 (by omega), if_neg (by omega), if_neg (by omega)]
      exact ⟨b2, rfl⟩
  exact ⟨(key i hi).1, sum_congr rfl fun k hk =>
    (key k (diag_mono hi (Nat.lt_succ_iff.1 (mem_range.1 hk)))).2⟩

/-- Every slack of the new partition is a slack of the old one. -/
theorem slack_sh_of {i : ℕ} (hi : (i, i) ∈ sh μ) : ∃ k, (k, k) ∈ μ ∧ slack (sh μ) i = slack μ k := by
  by_cases h1 : (i, i) ∈ μ
  · exact ⟨i, h1, (slack_sh h h1).2⟩
  have h0 : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.2 (by have := h.2.1; omega)
  refine ⟨0, h0, ?_⟩
  have b1 := YoungDiagram.mem_iff_lt_rowLen.1 hi
  rw [YoungDiagram.mem_iff_lt_rowLen] at h1
  rw [rowLen_sh h, shRow] at b1
  have hi1 : i = 1 := by
    by_contra hne
    rw [if_neg hne] at b1
    split_ifs at b1 <;> omega
  subst hi1
  have hc : μ.colLen 1 < 2 := by have := row_col μ 1 1; omega
  have hr : μ.rowLen 1 = 1 := by
    have := (row_col μ 1 0).2 (by have := h.2.1; omega)
    omega
  rw [show (1 : ℕ) = 0 + 1 from rfl, slack_succ, slack_sh_zero h, zero_add, colLen_sh_one h,
    rowLen_sh h, shRow, if_pos rfl, hr, max_eq_right hc.le]
  norm_num

end sh

theorem sh_inj {μ ν : YoungDiagram} (h : Ok μ) (h' : Ok ν) (e : sh μ = sh ν) : μ = ν := by
  have c1 := colLen_sh_one h
  have r1 := rowLen_sh h 1
  rw [e, colLen_sh_one h'] at c1
  rw [e, rowLen_sh h', shRow, shRow, if_pos rfl, if_pos rfl] at r1
  have a1 := row_col μ 1 1
  have a2 := row_col ν 1 1
  have b1 := h.1
  have b2 := h'.1
  have hc : μ.colLen 1 = ν.colLen 1 := by omega
  have p1 := (row_col μ 1 0)
  have q1 := h.2.1
  have q2 := h'.2.1
  refine ext_row fun i => ?_
  have r2 := rowLen_sh h i
  rw [e, rowLen_sh h', shRow, shRow, hc] at r2
  by_cases hi : i = 1
  · subst hi; omega
  rw [if_neg hi, if_neg hi] at r2
  split_ifs at r2 with h3
  · have s1 := row_col μ i 1
    have s2 := row_col ν i 1
    have s3 := row_col μ i 0
    have s4 := row_col ν i 0
    omega
  · exact r2.symm

theorem ok_of_mem {n j : ℕ} (hj : 3 * (j + 1) ≤ n) {μ : YoungDiagram} (h : μ ∈ FLarge n j) :
    Ok μ := by
  have h0 := pos_of_mem (by omega) h
  obtain ⟨hc, hs, hr, -⟩ := (mem_FLarge (by omega) (by omega)).1 h
  have hs0 := hs 0 (YoungDiagram.mem_iff_lt_colLen.2 h0)
  rw [slack_zero] at hs0
  have h1 : 1 ≤ μ.colLen 1 := by have := row_col μ 0 1; omega
  have h2 := size_one h1
  refine ⟨h1, by omega, ?_⟩
  by_cases h3 : 2 ≤ μ.colLen 1
  · have := size_two h3
    omega
  · have := row_col μ 1 1
    omega

theorem sh_mem {n j : ℕ} (hj : 3 * (j + 1) ≤ n) {μ : YoungDiagram} (h : μ ∈ FLarge n j) :
    sh μ ∈ FLarge (n + 1) (j + 1) := by
  have ok := ok_of_mem hj h
  obtain ⟨hc, hs, hr, i, hi, hi1⟩ := (mem_FLarge (by omega) (by omega)).1 h
  refine (mem_FLarge (by omega) (by omega)).2 ⟨by rw [card_sh ok]; omega, fun k hk => ?_, ?_, ?_⟩
  · obtain ⟨l, hl, e⟩ := slack_sh_of ok hk
    rw [e]; exact hs l hl
  · rw [rowLen_sh ok, shRow, if_neg (by omega), if_neg (by omega)]; omega
  · obtain ⟨a, b⟩ := slack_sh ok hi
    exact ⟨i, a, b ▸ hi1⟩

/-! ### A partition that is missed -/

/-- `D, 2, ..., 2, 1, ..., 1` with `2 j + 1` twos and `D + 2` parts. -/
def wRow (D j i : ℕ) : ℕ :=
  if i = 0 then D else if i < 2 * j + 2 then 2 else if i < D + 2 then 1 else 0

theorem exists_missed {n j : ℕ} (hj : 3 * (j + 1) ≤ n) :
    ∃ w ∈ FLarge (n + 1) (j + 1), w.rowLen 1 = 2 ∧ w.colLen 1 = 2 * j + 2 := by
  obtain ⟨D, hD⟩ : ∃ D, n = D + j := ⟨n - j, by omega⟩
  have hf : Antitone (wRow D j) := by
    refine antitone_nat_of_succ_le fun i => ?_
    by_cases hi : i = 0
    · subst hi; unfold wRow; split_ifs <;> omega
    · simp only [wRow, hi, Nat.succ_ne_zero, if_false]; split_ifs <;> omega
  have hrow : ∀ i, (ofRows (wRow D j) hf (D + 2)).rowLen i = wRow D j i :=
    rowLen_ofRows _ _ _ fun i hi => by unfold wRow; split_ifs <;> omega
  have hc0 : (ofRows (wRow D j) hf (D + 2)).colLen 0 = D + 2 :=
    col_eq fun i => by rw [hrow]; unfold wRow; split_ifs <;> omega
  have hc1 : (ofRows (wRow D j) hf (D + 2)).colLen 1 = 2 * j + 2 :=
    col_eq fun i => by rw [hrow]; unfold wRow; split_ifs <;> omega
  have hr0 : (ofRows (wRow D j) hf (D + 2)).rowLen 0 = D := by rw [hrow]; rfl
  have hr1 : (ofRows (wRow D j) hf (D + 2)).rowLen 1 = 2 := by
    rw [hrow, wRow, if_neg (by omega), if_pos (by omega)]
  have hs0 : slack (ofRows (wRow D j) hf (D + 2)) 0 = 1 := by
    rw [slack_zero, hc0, hr0]; push_cast; ring
  refine ⟨ofRows (wRow D j) hf (D + 2), (mem_FLarge (by omega) (by omega)).2 ⟨?_, ?_, ?_, ?_⟩,
    hr1, hc1⟩
  · have s1 : ∑ i ∈ range (2 * j + 1), (ofRows (wRow D j) hf (D + 2)).rowLen (1 + i) =
        ∑ i ∈ range (2 * j + 1), 2 := by
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [hrow]; unfold wRow; split_ifs <;> omega
    have s2 : ∑ i ∈ range (D - 2 * j), (ofRows (wRow D j) hf (D + 2)).rowLen
        (1 + ((2 * j + 1) + i)) = ∑ i ∈ range (D - 2 * j), 1 := by
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [hrow]; unfold wRow; split_ifs <;> omega
    rw [card_eq_sum _ (1 + ((2 * j + 1) + (D - 2 * j))) (by omega), sum_range_add, sum_range_add,
      sum_range_one, hr0, s1, s2]
    simp only [sum_const, card_range, smul_eq_mul]
    omega
  · intro i hi
    have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hi
    rw [hrow] at h1
    have h2 : i = 0 ∨ i = 1 := by
      unfold wRow at h1
      split_ifs at h1 <;> omega
    rcases h2 with rfl | rfl
    · rw [hs0]; norm_num
    · rw [show (1 : ℕ) = 0 + 1 from rfl, slack_succ, hs0, zero_add, hc1, hr1]
      push_cast; omega
  · rw [hr0]; omega
  · exact ⟨0, YoungDiagram.mem_iff_lt_colLen.2 (by omega), hs0.le⟩

/-- The last third of Wang's seventh conjecture: for `3 (j + 1) ≤ n`, fewer forcibly connected
partitions of `2 n` have largest part `n - j` than largest part `n - (j + 1)`. -/
theorem conjecture_seven_end {n j : ℕ} (hj : 3 * (j + 1) ≤ n) :
    (FLarge n j).card < (FLarge n (j + 1)).card := by
  classical
  rw [largest_stable (n := n) (j := j + 1) (by omega) hj]
  have h1 : ((FLarge n j).image sh).card = (FLarge n j).card :=
    card_image_of_injOn fun μ hμ ν hν e => sh_inj (ok_of_mem hj hμ) (ok_of_mem hj hν) e
  rw [← h1]
  refine card_lt_card ((ssubset_iff_of_subset fun x hx => ?_).2 ?_)
  · obtain ⟨μ, hμ, rfl⟩ := mem_image.1 hx
    exact sh_mem hj hμ
  · obtain ⟨w, hw, h2, h3⟩ := exists_missed hj
    refine ⟨w, hw, fun hx => ?_⟩
    obtain ⟨μ, hμ, rfl⟩ := mem_image.1 hx
    have ok := ok_of_mem hj hμ
    rw [rowLen_sh ok, shRow, if_pos rfl] at h2
    rw [colLen_sh_one ok] at h3
    have := row_col μ 1 1
    omega

end Forcibly
