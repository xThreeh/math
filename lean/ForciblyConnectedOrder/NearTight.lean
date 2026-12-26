/-
Copyright (c) 2026 Franco Ceballos Rastello. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franco Ceballos Rastello
-/
import ForciblyConnectedOrder.ErdosGallai

/-!
# Nearly tight partitions are forcibly connected

`TypeII μ` says that some slack of `μ` is at most 1. A disconnected realization makes every slack
at least 2, so a graphical partition of type (II) is forcibly connected (`forced_of_typeII`). With
two or more parts equal to 1 the converse holds (`typeII_of_forced`).
-/

open Finset

namespace Forcibly

/-- If a realization of `μ` is disconnected, every slack inside the Durfee square is at least 2. -/
theorem two_le_slack {μ : YoungDiagram} {G : SimpleGraph (Fin (μ.colLen 0))} (hG : Realizes μ G)
    (hc : ¬ G.Connected) (i : ℕ) (hi : (i, i) ∈ μ) : 2 ≤ slack μ i := by
  classical
  have k1 : ∀ x y, y < μ.rowLen x ↔ x < μ.colLen y := row_col μ
  have hin : i < μ.colLen 0 := (mem_col μ i 0).1 (μ.up_left_mem le_rfl (Nat.zero_le _) hi)
  let g : ℕ → Fin (μ.colLen 0) → Prop := fun k v => ∃ h : k < μ.colLen 0, G.Adj ⟨k, h⟩ v
  have hrow : ∀ k ∈ range (i + 1), μ.rowLen k = ∑ v, if g k v then 1 else 0 := by
    intro k hk
    have hk' : k < μ.colLen 0 := by have := mem_range.1 hk; omega
    rw [← hG ⟨k, hk'⟩, ← card_filter, ← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [g, hk']
  have hcol : ∀ k ∈ range (i + 1), μ.colLen k =
      ∑ v : Fin (μ.colLen 0), if k < μ.rowLen v then 1 else 0 := by
    intro k _
    rw [← card_filter]
    have e : (univ.filter fun v : Fin (μ.colLen 0) => k < μ.rowLen v).map Fin.valEmbedding =
        range (μ.colLen k) := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact (k1 _ _).1 hv
      · intro hx
        have := μ.colLen_anti 0 k (Nat.zero_le _)
        exact ⟨⟨x, by omega⟩, (k1 _ _).2 hx, rfl⟩
    rw [← card_map Fin.valEmbedding, e, card_range]
  have hpos : ∀ v : Fin (μ.colLen 0), 0 < μ.rowLen v := fun v => (k1 _ _).2 v.2
  have hbig : ∀ v : Fin (μ.colLen 0), (v : ℕ) < i + 1 → i + 1 ≤ μ.rowLen v := fun v hv =>
    (mem_row μ v i).1 (μ.up_left_mem (by omega) le_rfl hi)
  -- two different vertices where the inequality is strict
  obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q : Fin (μ.colLen 0), p ≠ q ∧
      (∑ k ∈ range (i + 1), if g k p then 1 else 0) + (if (p : ℕ) < i + 1 then 1 else 0) + 1 ≤
        ∑ k ∈ range (i + 1), (if k < μ.rowLen p then 1 else 0) ∧
      (∑ k ∈ range (i + 1), if g k q then 1 else 0) + (if (q : ℕ) < i + 1 then 1 else 0) + 1 ≤
        ∑ k ∈ range (i + 1), (if k < μ.rowLen q then 1 else 0) := by
    have e1 : ∀ v : Fin (μ.colLen 0), (range (i + 1)).filter (fun k => k < μ.rowLen v) =
        range (min (i + 1) (μ.rowLen v)) := by
      intro v; ext x; simp only [mem_filter, mem_range]; omega
    -- inside the square: a missing neighbor
    have inside : ∀ x y : Fin (μ.colLen 0), (x : ℕ) < i + 1 → (y : ℕ) < i + 1 → x ≠ y →
        ¬ G.Adj y x →
        (∑ k ∈ range (i + 1), if g k x then 1 else 0) + (if (x : ℕ) < i + 1 then 1 else 0) + 1 ≤
        ∑ k ∈ range (i + 1), (if k < μ.rowLen x then 1 else 0) := by
      intro x y hx hy hxy hadj
      rw [← card_filter, ← card_filter, e1, card_range, if_pos hx]
      have hxy' : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
      have b2 : (range (i + 1)).filter (fun k => g k x) ⊆ ((range (i + 1)).erase x).erase y := by
        intro k hk
        rw [mem_filter] at hk
        refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, hk.1⟩⟩
        · rintro rfl
          obtain ⟨_, ha⟩ := hk.2
          exact hadj ha
        · rintro rfl
          obtain ⟨_, ha⟩ := hk.2
          exact G.loopless.irrefl _ ha
      have b3 := card_le_card b2
      rw [card_erase_of_mem (mem_erase.2 ⟨hxy'.symm, mem_range.2 hy⟩),
        card_erase_of_mem (mem_range.2 hx), card_range] at b3
      have := hbig x hx
      have : 1 ≤ i := by omega
      omega
    -- outside the square: no neighbor there
    have outside : ∀ x : Fin (μ.colLen 0), (∀ y : Fin (μ.colLen 0), (y : ℕ) < i + 1 →
        ¬ G.Adj y x ∧ x ≠ y) →
        (∑ k ∈ range (i + 1), if g k x then 1 else 0) + (if (x : ℕ) < i + 1 then 1 else 0) + 1 ≤
        ∑ k ∈ range (i + 1), (if k < μ.rowLen x then 1 else 0) := by
      intro x h
      have hx : ¬ (x : ℕ) < i + 1 := fun hx => (h x hx).2 rfl
      rw [← card_filter, ← card_filter, e1, card_range, if_neg hx]
      have : (range (i + 1)).filter (fun k => g k x) = ∅ := by
        refine filter_eq_empty_iff.2 fun k hk => ?_
        rintro ⟨h1, h2⟩
        exact (h ⟨k, h1⟩ (mem_range.1 hk)).1 h2
      rw [this, card_empty]
      have := hpos x
      omega
    let o : Fin (μ.colLen 0) := ⟨0, by omega⟩
    have : Nonempty (Fin (μ.colLen 0)) := ⟨o⟩
    obtain ⟨w, hw⟩ : ∃ w, ¬ G.Reachable o w := by
      by_contra h
      push Not at h
      exact hc ⟨fun a b => (h a).symm.trans (h b)⟩
    by_cases hS : ∃ x : Fin (μ.colLen 0), (x : ℕ) < i + 1 ∧ ¬ G.Reachable o x
    · obtain ⟨x, hx, hr⟩ := hS
      have hne : o ≠ x := by rintro rfl; exact hr (SimpleGraph.Reachable.refl _)
      have ho : (o : ℕ) < i + 1 := Nat.succ_pos i
      exact ⟨o, x, hne, inside o x ho hx hne fun h => hr h.symm.reachable,
        inside x o hx ho hne.symm fun h => hr h.reachable⟩
    · push Not at hS
      have hne : (G.neighborSet w).Nonempty := by
        rw [← Set.ncard_pos, hG w]; exact hpos w
      obtain ⟨z, hz⟩ := hne
      have hz' : ¬ G.Reachable o z := fun h => hw (h.trans (SimpleGraph.Adj.reachable hz).symm)
      have out : ∀ x, ¬ G.Reachable o x → ∀ y : Fin (μ.colLen 0), (y : ℕ) < i + 1 →
          ¬ G.Adj y x ∧ x ≠ y := fun x hx y hy =>
        ⟨fun h => hx ((hS y hy).trans h.reachable), by rintro rfl; exact hx (hS _ hy)⟩
      exact ⟨w, z, G.ne_of_adj hz, outside w (out w hw), outside z (out z hz')⟩
  have hv : ∀ v : Fin (μ.colLen 0), (∑ k ∈ range (i + 1), if g k v then 1 else 0) +
      (if (v : ℕ) < i + 1 then 1 else 0) + ((if v = p then 1 else 0) + (if v = q then 1 else 0)) ≤
        ∑ k ∈ range (i + 1), if k < μ.rowLen v then 1 else 0 := by
    intro v
    by_cases h1 : v = p
    · subst h1; rw [if_pos rfl, if_neg hpq]; exact hp
    by_cases h2 : v = q
    · subst h2; rw [if_neg h1, if_pos rfl]; omega
    rw [if_neg h1, if_neg h2]
    rw [← card_filter, ← card_filter]
    have e1 : (range (i + 1)).filter (fun k => k < μ.rowLen v) = range (min (i + 1) (μ.rowLen v)) := by
      ext x; simp only [mem_filter, mem_range]; omega
    rw [e1, card_range]
    have b1 : ((range (i + 1)).filter fun k => g k v).card ≤ μ.rowLen v := by
      rw [← hG v, ← Set.ncard_image_of_injective _ Fin.val_injective, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro k hk
      obtain ⟨hk', ha⟩ := (mem_filter.1 (mem_coe.1 hk)).2
      exact ⟨⟨k, hk'⟩, ha.symm, rfl⟩
    split_ifs with hvi
    · have b2 : (range (i + 1)).filter (fun k => g k v) ⊆ (range (i + 1)).erase v := by
        intro k hk
        rw [mem_filter] at hk
        refine mem_erase.2 ⟨?_, hk.1⟩
        rintro rfl
        obtain ⟨_, ha⟩ := hk.2
        exact G.loopless.irrefl _ ha
      have b3 := card_le_card b2
      rw [card_erase_of_mem (mem_range.2 hvi), card_range] at b3
      have b4 := hbig v hvi
      omega
    · have b3 := card_filter_le (range (i + 1)) (fun k => g k v)
      rw [card_range] at b3
      omega
  have h1 := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin (μ.colLen 0)))) => hv v
  rw [sum_add_distrib, sum_add_distrib, sum_comm, ← sum_congr rfl hrow, sum_comm (s := univ),
    ← sum_congr rfl hcol, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _),
    if_pos (mem_univ _)] at h1
  have h2 : ∑ v : Fin (μ.colLen 0), (if (v : ℕ) < i + 1 then 1 else 0) = i + 1 := by
    rw [← card_filter]
    have e : (univ.filter fun v : Fin (μ.colLen 0) => (v : ℕ) < i + 1).map Fin.valEmbedding =
        range (i + 1) := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
    rw [← card_map Fin.valEmbedding, e, card_range]
  rw [h2] at h1
  unfold slack
  rw [sum_sub_distrib, sum_sub_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  have h3 : ((∑ k ∈ range (i + 1), μ.rowLen k : ℕ) : ℤ) + (i + 1 : ℕ) + 2 ≤
      (∑ k ∈ range (i + 1), μ.colLen k : ℕ) := by exact_mod_cast h1
  push_cast at h3 ⊢
  omega

/-- A partition with some slack at most 1 is forcibly connected. -/
theorem forced_of_typeII {μ : YoungDiagram} (h : TypeII μ) : ForciblyConnected μ := by
  intro G hG
  by_contra hc
  obtain ⟨i, hi, hs⟩ := h
  have := two_le_slack hG hc i hi
  omega

/-- With two or more parts equal to 1, a forcibly connected partition has some slack at most 1. -/
theorem typeII_of_forced {l : YoungDiagram} (he : Even l.card)
    (hI : l.colLen 1 + 2 ≤ l.colLen 0) (hf : ForciblyConnected l) : TypeII l := by
  classical
  by_contra hII
  have hII' : ∀ i, (i, i) ∈ l → 2 ≤ slack l i := by
    intro i hi
    by_contra h
    exact hII ⟨i, hi, by omega⟩
  have h00 : (0, 0) ∈ l := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
  have h4 : 4 ≤ l.colLen 0 := by
    have h1 := hII' 0 h00
    rw [slack_zero] at h1
    have h2 := YoungDiagram.mem_iff_lt_rowLen.1 h00
    omega
  set d := ofRows (delRow l) (delRow_anti l) (l.colLen 0) with hd
  have hrow : ∀ i, d.rowLen i = delRow l i := by
    refine rowLen_ofRows _ _ _ fun i hi => ?_
    unfold delRow
    split_ifs <;> omega
  have hcol0 : d.colLen 0 + 2 = l.colLen 0 := by
    have key : ∀ i, i < d.colLen 0 ↔ i + 2 < l.colLen 0 := by
      intro i
      rw [← row_col, hrow]
      have := row_col l i 0
      unfold delRow
      split_ifs <;> omega
    have a1 := key (d.colLen 0)
    have a2 := key (l.colLen 0 - 2)
    omega
  have hadd : addTwo d = l := by
    refine ext_row fun i => ?_
    rw [addTwo_row, hrow]
    have a1 := row_col l i 0
    have a2 := row_col l i 1
    unfold delRow
    split_ifs <;> omega
  have hdc : d.card + 2 = l.card := by
    have := addTwo_card d
    rw [hadd] at this
    exact this.symm
  have hmem : ∀ i, (i, i) ∈ d → (i, i) ∈ l := by
    intro i hi
    rw [YoungDiagram.mem_iff_lt_rowLen, hrow] at hi
    rw [YoungDiagram.mem_iff_lt_rowLen]
    unfold delRow at hi
    split_ifs at hi <;> omega
  have hcolk : ∀ k, k ≠ 0 → d.colLen k = l.colLen k := by
    intro k hk
    have key : ∀ i, i < d.colLen k ↔ i < l.colLen k := by
      intro i
      rw [← row_col, ← row_col, hrow]
      have a1 := row_col l i k
      have a3 := l.colLen_anti 1 k (by omega)
      unfold delRow
      split_ifs <;> omega
    have a1 := key (d.colLen k)
    have a2 := key (l.colLen k)
    omega
  have hslack : ∀ i, (i, i) ∈ d → slack d i = slack l i - 2 := by
    intro i hi
    have hterm : ∀ k ∈ range (i + 1), ((d.colLen k : ℤ) - d.rowLen k - 1)
        = ((l.colLen k : ℤ) - l.rowLen k - 1) + (if k = 0 then (-2 : ℤ) else 0) := by
      intro k hk
      have hkd := diag_mono hi (Nat.lt_succ_iff.1 (mem_range.1 hk))
      have hr : d.rowLen k = l.rowLen k := by
        rw [YoungDiagram.mem_iff_lt_rowLen, hrow] at hkd
        rw [hrow]
        unfold delRow at hkd ⊢
        split_ifs at hkd ⊢ <;> omega
      rw [hr]
      split_ifs with h
      · subst h; omega
      · rw [hcolk k h]; ring
    unfold slack
    rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq']
    simp
    ring
  have hdg : Graphical d := by
    refine (nashWilliams d ?_).2 fun i hi => ?_
    · obtain ⟨m, hm⟩ := he
      exact ⟨m - 1, by omega⟩
    · have := hII' i (hmem i hi)
      rw [hslack i hi]
      omega
  obtain ⟨G, hG, hc⟩ := addTwo_realize d (by omega) hdg
  have hf' : ForciblyConnected (addTwo d) := by rw [hadd]; exact hf
  exact hc (hf' G hG)

/-- The largest part and the number of parts, against the size. -/
theorem hook_le (μ : YoungDiagram) (h : 0 < μ.colLen 0) :
    μ.rowLen 0 + μ.colLen 0 ≤ μ.card + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, μ.colLen 0 = m + 1 := ⟨μ.colLen 0 - 1, by omega⟩
  rw [card_eq_sum μ _ le_rfl, hm, sum_range_succ']
  have : ∑ i ∈ range m, 1 ≤ ∑ i ∈ range m, μ.rowLen (i + 1) :=
    sum_le_sum fun i hi => (row_col μ (i + 1) 0).2 (by have := mem_range.1 hi; omega)
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at this
  omega

/-- With two or more parts equal to 1, forcibly connected is the same as nearly tight. -/
theorem forced_iff_typeII {l : YoungDiagram} (he : Even l.card)
    (hI : l.colLen 1 + 2 ≤ l.colLen 0) : ForciblyConnected l ↔ TypeII l :=
  ⟨typeII_of_forced he hI, forced_of_typeII⟩

open Classical in
/-- The forcibly connected partitions are at least as many as the nearly tight ones. -/
theorem card_typeII_le (n : ℕ) : ((GP n).filter TypeII).card ≤ F n :=
  card_le_card fun _ hx => mem_filter.2 ⟨(mem_filter.1 hx).1, forced_of_typeII (mem_filter.1 hx).2⟩

end Forcibly
