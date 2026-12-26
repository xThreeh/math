/-
Copyright (c) 2026 Franco Ceballos Rastello. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franco Ceballos Rastello
-/
import ForciblyConnectedOrder.NearTight

/-!
# The end of Wang's third conjecture

Fix the number `k ≥ 3` of parts. A graphical partition with `k` parts has size at most `k (k - 1)`.
When its size is `k (k - 1) - 2 j` with `2 j ≤ k`, it is always forcibly connected, and taking the
complement graph turns it into a graphical partition of `2 j`. So there are exactly `A j` of them
(`card_parts_eq`), and that number does not grow with the size (`conjecture_three_end`).
-/

open Finset

namespace Forcibly

/-- Degrees in the complement of a graph on `k` vertices, in decreasing order. -/
def cRow (k : ℕ) (μ : YoungDiagram) (i : ℕ) : ℕ :=
  if i < k then k - 1 - μ.rowLen (k - 1 - i) else 0

theorem cRow_anti (k : ℕ) (μ : YoungDiagram) : Antitone (cRow k μ) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have := μ.rowLen_anti (k - 1 - (i + 1)) (k - 1 - i) (by omega)
  unfold cRow
  split_ifs <;> omega

/-- The partition of the complement graph. -/
def comp (k : ℕ) (μ : YoungDiagram) : YoungDiagram := ofRows (cRow k μ) (cRow_anti k μ) k

theorem rowLen_comp (k : ℕ) (μ : YoungDiagram) (i : ℕ) : (comp k μ).rowLen i = cRow k μ i :=
  rowLen_ofRows _ _ _ (fun i hi => by unfold cRow; split_ifs <;> omega) i

theorem colLen_comp_le (k : ℕ) (μ : YoungDiagram) : (comp k μ).colLen 0 ≤ k := by
  have h := row_zero_iff (comp k μ) k
  rw [rowLen_comp, cRow, if_neg (lt_irrefl k)] at h
  exact h.1 rfl

theorem comp_comp {k : ℕ} {μ : YoungDiagram} (h0 : μ.colLen 0 ≤ k) (h1 : μ.rowLen 0 ≤ k - 1) :
    comp k (comp k μ) = μ := by
  refine ext_row fun i => ?_
  rw [rowLen_comp, cRow, rowLen_comp, cRow]
  by_cases hi : i < k
  · have := μ.rowLen_anti 0 i (Nat.zero_le _)
    rw [if_pos hi, if_pos (by omega), show k - 1 - (k - 1 - i) = i by omega]
    omega
  · rw [if_neg hi]
    exact ((row_zero_iff μ i).2 (by omega)).symm

theorem card_comp {k : ℕ} {μ : YoungDiagram} (h0 : μ.colLen 0 ≤ k) (h1 : μ.rowLen 0 ≤ k - 1) :
    (comp k μ).card + μ.card = k * (k - 1) := by
  rw [card_eq_sum _ k (colLen_comp_le k μ), card_eq_sum μ k h0,
    ← sum_range_reflect μ.rowLen k, ← sum_add_distrib]
  rw [sum_congr rfl (g := fun _ => k - 1)]
  · simp
  · intro i hi
    have := μ.rowLen_anti 0 (k - 1 - i) (Nat.zero_le _)
    rw [rowLen_comp, cRow, if_pos (mem_range.1 hi)]
    omega

/-- Vertices of degree 0 can be left out. -/
theorem gr_restrict {c M : ℕ} (hc : c ≤ M) {f : ℕ → ℕ} (hf : ∀ v, c ≤ v → f v = 0)
    (h : Gr M f) : Gr c f := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G.comap (Fin.castLE hc), fun v => ?_⟩
  rw [← Set.ncard_image_of_injective _ (Fin.castLE_injective hc)]
  have := hG (Fin.castLE hc v)
  rw [Fin.val_castLE] at this
  rw [← this]
  congr 1
  ext x
  simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx
    have hx0 : f x ≠ 0 := by
      rw [← hG x]
      exact ((Set.ncard_pos (Set.toFinite _)).2 ⟨_, hx.symm⟩).ne'
    have : (x : ℕ) < c := by
      by_contra hcon
      exact hx0 (hf x (by omega))
    exact ⟨⟨x, this⟩, hx, rfl⟩

theorem graphical_iff_gr {μ : YoungDiagram} {k : ℕ} (h0 : μ.colLen 0 ≤ k) (he : Even μ.card) :
    Graphical μ ↔ Gr k μ.rowLen :=
  ⟨fun h => gr_of_slack _ μ rfl k h0 he (slack_of_graphical h),
    fun h => gr_restrict h0 (fun v hv => (row_zero_iff μ v).2 hv) h⟩

theorem gr_comp {k : ℕ} {μ : YoungDiagram} (h : Gr k μ.rowLen) : Gr k (comp k μ).rowLen := by
  obtain ⟨G, hG⟩ := h
  refine ⟨Gᶜ.comap Fin.rev, fun v => ?_⟩
  rw [rowLen_comp, cRow, if_pos v.2, ← Set.ncard_image_of_injective _ Fin.rev_injective]
  have h1 : Fin.rev '' ((Gᶜ.comap Fin.rev).neighborSet v) =
      (G.neighborSet v.rev ∪ {v.rev})ᶜ := by
    ext x
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj,
      SimpleGraph.compl_adj, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, ⟨a, b⟩, rfl⟩
      exact fun hc => hc.elim b fun e => a e.symm
    · intro hx
      refine ⟨x.rev, ?_, Fin.rev_rev x⟩
      rw [Fin.rev_rev]
      exact ⟨fun e => hx (Or.inr e.symm), fun e => hx (Or.inl e)⟩
  have h2 : v.rev ∉ G.neighborSet v.rev := G.loopless.irrefl _
  have h3 := Set.ncard_add_ncard_compl (G.neighborSet v.rev ∪ {v.rev})
  rw [Set.union_singleton, Set.ncard_insert_of_notMem h2, hG, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h3
  rw [h1, Set.union_singleton]
  have h4 : ((v.rev : Fin k) : ℕ) = k - 1 - v := by rw [Fin.val_rev]; omega
  rw [h4] at h3
  omega

theorem graphical_row_lt {μ : YoungDiagram} (hg : Graphical μ) (h : 0 < μ.colLen 0) :
    μ.rowLen 0 + 1 ≤ μ.colLen 0 := by
  have h1 := slack_of_graphical hg 0 (YoungDiagram.mem_iff_lt_colLen.2 h)
  rw [slack_zero] at h1
  omega

/-- With `k ≥ 3` parts and at most `k / 2` edges missing, every realization is connected. -/
theorem forced_of_dense {μ : YoungDiagram} {k j : ℕ} (hk : 3 ≤ k) (hj : 2 * j ≤ k)
    (h0 : μ.colLen 0 = k) (hc : μ.card + 2 * j = k * (k - 1)) : ForciblyConnected μ := by
  classical
  subst h0
  intro G hG
  by_contra hcon
  have : Nonempty (Fin (μ.colLen 0)) := ⟨⟨0, by omega⟩⟩
  have h1 : ¬ G.Preconnected := fun hp => hcon ⟨hp⟩
  unfold SimpleGraph.Preconnected at h1
  push Not at h1
  obtain ⟨u, w, huw⟩ := h1
  have hne : u ≠ w := by rintro rfl; exact huw (SimpleGraph.Reachable.refl _)
  have huniv : ({u, w} : Set (Fin (μ.colLen 0))).ncard = 2 := Set.ncard_pair hne
  have hcompl := Set.ncard_add_ncard_compl ({u, w} : Set (Fin (μ.colLen 0)))
  rw [huniv, Nat.card_eq_fintype_card, Fintype.card_fin] at hcompl
  -- `u` and `w` share no neighbor
  have hd : Disjoint (G.neighborSet u) (G.neighborSet w) := by
    refine Set.disjoint_left.2 fun x hx hy => huw ?_
    exact (SimpleGraph.Adj.reachable hx).trans (SimpleGraph.Adj.reachable hy).symm
  have h2 : μ.rowLen u + μ.rowLen w ≤ μ.colLen 0 - 2 := by
    rw [← hG u, ← hG w, ← Set.ncard_union_eq hd]
    have : G.neighborSet u ∪ G.neighborSet w ⊆ ({u, w} : Set (Fin (μ.colLen 0)))ᶜ := by
      rintro x (hx | hx) hcx
      · rcases hcx with rfl | rfl
        · exact G.loopless.irrefl _ hx
        · exact huw (SimpleGraph.Adj.reachable hx)
      · rcases hcx with rfl | rfl
        · exact huw (SimpleGraph.Adj.reachable hx).symm
        · exact G.loopless.irrefl _ hx
    have := Set.ncard_le_ncard this
    omega
  -- any vertex misses itself and one of them
  have h3 : ∀ x ∈ (univ.erase u).erase w, μ.rowLen x ≤ μ.colLen 0 - 2 := by
    intro x hx
    have hxw : x ≠ w := (mem_erase.1 hx).1
    have hxu : x ≠ u := (mem_erase.1 (mem_erase.1 hx).2).1
    rw [← hG x]
    have key : ∀ y, x ≠ y → ¬ G.Adj x y → (G.neighborSet x).ncard ≤ μ.colLen 0 - 2 := by
      intro y hxy ha
      have h4 : G.neighborSet x ⊆ ({x, y} : Set (Fin (μ.colLen 0)))ᶜ := by
        rintro z hz (rfl | rfl)
        · exact G.loopless.irrefl _ hz
        · exact ha hz
      have h5 := Set.ncard_le_ncard h4
      have h6 := Set.ncard_add_ncard_compl ({x, y} : Set (Fin (μ.colLen 0)))
      rw [Set.ncard_pair hxy, Nat.card_eq_fintype_card, Fintype.card_fin] at h6
      omega
    by_cases ha : G.Adj x u
    · exact key w hxw fun hb => huw (ha.symm.reachable.trans hb.reachable)
    · exact key u hxu ha
  have h4 := sum_le_sum h3
  have h5 : μ.card = ∑ v : Fin (μ.colLen 0), μ.rowLen v := by
    rw [card_eq_sum μ _ le_rfl, Finset.sum_range]
  rw [← add_sum_erase _ _ (mem_univ u),
    ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ w⟩)] at h5
  rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.2 ⟨hne.symm, mem_univ w⟩),
    card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at h4
  obtain ⟨m, hm⟩ : ∃ m, μ.colLen 0 = m + 3 := ⟨μ.colLen 0 - 3, by omega⟩
  generalize (∑ x ∈ (univ.erase u).erase w, μ.rowLen x) = S at h4 h5
  generalize μ.rowLen u = a at h2 h5
  generalize μ.rowLen w = b at h2 h5
  rw [hm] at h2 h4 hc hj
  simp only [show m + 3 - 2 = m + 1 by omega, show m + 2 - 1 = m + 1 by omega,
    show m + 3 - 1 = m + 2 by omega] at h2 h4 hc
  nlinarith

open Classical in
/-- Forcibly connected partitions of `2 n` with exactly `k` parts. -/
noncomputable def FParts (n k : ℕ) : Finset YoungDiagram :=
  (GP n).filter fun μ => μ.colLen 0 = k ∧ ForciblyConnected μ

/-- With `k ≥ 3` parts and size `k (k - 1) - 2 j`, `2 j ≤ k`, the count is `A j`. -/
theorem card_parts_eq {n k j : ℕ} (hk : 3 ≤ k) (hj : 2 * j ≤ k) (hn : 2 * n + 2 * j = k * (k - 1)) :
    (FParts n k).card = A j := by
  classical
  have small : ∀ ν ∈ GP j, ν.colLen 0 ≤ k ∧ ν.rowLen 0 + 2 ≤ k := by
    intro ν hν
    obtain ⟨h1, h2⟩ := mem_GP.1 hν
    by_cases h0 : 0 < ν.colLen 0
    · have h3 := hook_le ν h0
      have h4 := graphical_row_lt h2 h0
      have h5 : 0 < ν.rowLen 0 := (row_col ν 0 0).2 h0
      omega
    · have := (row_zero_iff ν 0).2 (by omega)
      omega
  have large : ∀ μ ∈ FParts n k, μ.colLen 0 = k ∧ μ.rowLen 0 ≤ k - 1 := by
    intro μ hμ
    obtain ⟨h1, h2, _⟩ := mem_filter.1 hμ
    have := graphical_row_lt (mem_GP.1 h1).2 (by omega)
    omega
  refine card_nbij' (comp k) (comp k) ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := large μ hμ
    obtain ⟨h3, h4⟩ := mem_GP.1 (mem_filter.1 hμ).1
    have h5 := card_comp h1.le h2
    have h6 : (comp k μ).card = 2 * j := by omega
    refine mem_GP.2 ⟨h6, ?_⟩
    rw [graphical_iff_gr (colLen_comp_le k μ) (h6 ▸ even_two_mul j)]
    exact gr_comp ((graphical_iff_gr h1.le (h3 ▸ even_two_mul n)).1 h4)
  · intro ν hν
    obtain ⟨h1, h2⟩ := small ν hν
    obtain ⟨h3, h4⟩ := mem_GP.1 hν
    have h5 := card_comp h1 (by omega)
    have h6 : (comp k ν).card = 2 * n := by omega
    have h7 : (comp k ν).colLen 0 = k := by
      refine le_antisymm (colLen_comp_le k ν) ?_
      by_contra hcon
      have h8 := (row_zero_iff (comp k ν) (k - 1)).2 (by omega)
      rw [rowLen_comp, cRow, if_pos (by omega), show k - 1 - (k - 1) = 0 by omega] at h8
      omega
    refine mem_filter.2 ⟨mem_GP.2 ⟨h6, ?_⟩, h7, forced_of_dense hk hj h7 (by omega)⟩
    rw [graphical_iff_gr (colLen_comp_le k ν) (h6 ▸ even_two_mul n)]
    exact gr_comp ((graphical_iff_gr h1 (h3 ▸ even_two_mul j)).1 h4)
  · intro μ hμ
    obtain ⟨h1, h2⟩ := large μ hμ
    exact comp_comp h1.le h2
  · intro ν hν
    obtain ⟨h1, h2⟩ := small ν hν
    exact comp_comp h1 (by omega)

theorem card_eq_zero_iff_bot (μ : YoungDiagram) : μ.card = 0 ↔ μ = ⊥ := by
  rw [YoungDiagram.card, Finset.card_eq_zero, ← YoungDiagram.cells_bot]
  exact ⟨fun h => YoungDiagram.ext h, fun h => by rw [h]⟩

/-- `A` never goes down. -/
theorem A_le_succ (j : ℕ) : A j ≤ A (j + 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h1 : A 0 ≤ 1 := card_le_one.2 fun a ha b hb => by
      rw [(card_eq_zero_iff_bot a).1 (mem_GP.1 ha).1, (card_eq_zero_iff_bot b).1 (mem_GP.1 hb).1]
    have h2 : 0 < A 1 := by
      have h3 := addTwo_card ⊥
      have h4 : (⊥ : YoungDiagram).colLen 0 = 0 := by
        by_contra h
        exact YoungDiagram.notMem_bot (0, 0) (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero h))
      have h5 := addTwo_row ⊥
      have h6 := addTwo_col ⊥
      rw [(card_eq_zero_iff_bot ⊥).2 rfl] at h3
      refine card_pos.2 ⟨addTwo ⊥, mem_GP.2 ⟨h3, (nashWilliams _ (h3 ▸ even_two)).2 fun i hi => ?_⟩⟩
      have h7 := YoungDiagram.mem_iff_lt_rowLen.1 hi
      have h8 := h5 i
      rw [h4] at h8
      have : i = 0 := by split_ifs at h8 <;> omega
      subst this
      rw [slack_zero, h6, h4]
      simp at h8
      omega
    exact h1.trans h2
  · have := F_add_le (j + 1) (by omega)
    rw [Nat.add_sub_cancel] at this
    omega

/-- The end of Wang's third conjecture: with `k` parts, along the sizes
`k (k - 1) - 2 j` for `2 j ≤ k`, the count does not go up when the size grows by 2. -/
theorem conjecture_three_end {n k : ℕ} (hk : 3 ≤ k) (h1 : k * (k - 1) ≤ 2 * n + k)
    (h2 : 2 * (n + 1) ≤ k * (k - 1)) : (FParts (n + 1) k).card ≤ (FParts n k).card := by
  obtain ⟨m, hm⟩ : Even (k * (k - 1)) := Nat.even_mul_pred_self k
  rw [card_parts_eq (n := n) (j := m - n) hk (by omega) (by omega),
    card_parts_eq (n := n + 1) (j := m - (n + 1)) hk (by omega) (by omega), show m - n = m - (n + 1) + 1 by omega]
  exact A_le_succ _

/-- The last count is 1: only the complete graph. -/
theorem card_parts_last {n k : ℕ} (hk : 3 ≤ k) (h : 2 * n = k * (k - 1)) :
    (FParts n k).card = 1 := by
  rw [card_parts_eq (j := 0) hk (by omega) (by omega)]
  have h1 : (⊥ : YoungDiagram).card = 0 := (card_eq_zero_iff_bot ⊥).2 rfl
  refine card_eq_one.2 ⟨⊥, ?_⟩
  ext μ
  rw [mem_GP, mem_singleton]
  refine ⟨fun hμ => (card_eq_zero_iff_bot μ).1 hμ.1, ?_⟩
  rintro rfl
  refine ⟨h1, (nashWilliams ⊥ (h1 ▸ Even.zero)).2 fun i hi => ?_⟩
  exact absurd hi (YoungDiagram.notMem_bot _)

end Forcibly
