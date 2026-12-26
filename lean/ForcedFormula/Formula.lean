import ForcedFormula.Surgery

/-!
# The exact formula

`F(n) + A(n-1) + N(n) = A(n)` for `n ≥ 2`, where `N(n)` counts the graphical partitions of `2n` with at most one
part equal to 1 that are not forcibly connected.
-/

open Finset

namespace Forcibly

/-- The rows of `μ` without the last two. -/
def delRow (μ : YoungDiagram) (i : ℕ) : ℕ := if i + 2 < μ.colLen 0 then μ.rowLen i else 0

theorem delRow_anti (μ : YoungDiagram) : Antitone (delRow μ) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have := μ.rowLen_anti i (i + 1) (by omega)
  unfold delRow
  split_ifs <;> omega

/-- The number of parts equal to 1. -/
def ones (μ : YoungDiagram) : ℕ := μ.colLen 0 - μ.colLen 1

/-- Graphical partitions of `2n` with at most one part equal to 1 that are not forcibly connected. -/
noncomputable def N (n : ℕ) : ℕ := by
  classical exact ((GP n).filter fun l => ones l ≤ 1 ∧ ¬ ForciblyConnected l).card

theorem ones_addTwo (d : YoungDiagram) : 2 ≤ ones (addTwo d) := by
  have key : ∀ i, i < (addTwo d).colLen 1 → i < d.colLen 0 := by
    intro i hi
    rw [← row_col, addTwo_row] at hi
    by_contra h
    split_ifs at hi <;> omega
  have h1 : (addTwo d).colLen 1 ≤ d.colLen 0 := by
    by_contra h
    exact absurd (key (d.colLen 0) (by omega)) (lt_irrefl _)
  have := addTwo_col d
  unfold ones
  omega

/-- A partition with two parts 1 and a disconnected realization is `d ∪ {1, 1}` with `d` graphical. -/
theorem exists_addTwo {l : YoungDiagram} (h1 : 2 ≤ ones l) {G : SimpleGraph (Fin (l.colLen 0))}
    (hG : Realizes l G) (hc : ¬ G.Connected) : ∃ d, Graphical d ∧ addTwo d = l := by
  unfold ones at h1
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
  refine ⟨d, ?_, hadd⟩
  have leaf : ∀ w : Fin (l.colLen 0), l.colLen 1 ≤ w → ∃ c, ∀ z, G.Adj w z ↔ z = c := by
    intro w hw
    have a1 := row_col l w 0
    have a2 := row_col l w 1
    have h := hG w
    rw [show l.rowLen w = 1 by have := w.2; omega, Set.ncard_eq_one] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, fun z => by rw [← SimpleGraph.mem_neighborSet, hc, Set.mem_singleton_iff]⟩
  have h0 : ∀ w, ∃ z, G.Adj w z := by
    intro w
    have a1 := row_col l w 0
    have h := hG w
    have : (G.neighborSet w).Nonempty := by
      rw [← Set.ncard_pos, h]
      have := w.2
      omega
    exact this
  let u : Fin (l.colLen 0) := ⟨d.colLen 0, by omega⟩
  let v : Fin (l.colLen 0) := ⟨d.colLen 0 + 1, by omega⟩
  obtain ⟨a, ha⟩ := leaf u (by change _ ≤ d.colLen 0; omega)
  obtain ⟨b, hb⟩ := leaf v (by change _ ≤ d.colLen 0 + 1; omega)
  obtain ⟨H, hHu, hHv, hH⟩ := remove_leaves hc h0 (u := u) (v := v) (by simp [u, v]) ha hb
  let f : Fin (d.colLen 0) → Fin (l.colLen 0) := Fin.castLE (by omega)
  have hf : Function.Injective f := Fin.castLE_injective _
  refine ⟨H.comap f, fun w => ?_⟩
  have himg : f '' (H.comap f).neighborSet w = H.neighborSet (f w) := by
    ext z
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj]
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · have z1 : (z : ℕ) ≠ d.colLen 0 := fun h => hHu (f w) (by rwa [show u = z from Fin.ext h.symm])
      have z2 : (z : ℕ) ≠ d.colLen 0 + 1 := fun h => hHv (f w) (by rwa [show v = z from Fin.ext h.symm])
      have : (z : ℕ) < d.colLen 0 := by have := z.2; omega
      exact ⟨⟨z, this⟩, hz, rfl⟩
  have hw := w.2
  rw [← Set.ncard_image_of_injective _ hf, himg, hH, hG, hrow]
  · unfold delRow
    rw [if_pos (by omega)]
    rfl
  · intro h
    have := congrArg Fin.val h
    simp [f, u] at this
    omega
  · intro h
    have := congrArg Fin.val h
    simp [f, v] at this
    omega

open Classical in
/-- **Exact formula.** For `n ≥ 2` the graphical partitions of `2n` are the forcibly connected ones, one for each
graphical partition of `2(n-1)`, and those with at most one part 1 that are not forcibly connected. -/
theorem F_formula (n : ℕ) (hn : 2 ≤ n) : F n + A (n - 1) + N n = A n := by
  have h1 : ((GP (n - 1)).image addTwo).card = A (n - 1) := card_image_of_injective _ addTwo_inj
  have h2 : (GP n).filter (fun l => ¬ ForciblyConnected l)
      = (GP (n - 1)).image addTwo ∪ (GP n).filter (fun l => ones l ≤ 1 ∧ ¬ ForciblyConnected l) := by
    ext l
    simp only [mem_union, mem_filter, mem_image]
    refine ⟨fun ⟨hl, hc⟩ => ?_, ?_⟩
    · by_cases h : ones l ≤ 1
      · exact Or.inr ⟨hl, h, hc⟩
      · left
        have hc' := hc
        unfold ForciblyConnected at hc'
        push Not at hc'
        obtain ⟨G, hG, hG'⟩ := hc'
        obtain ⟨d, hd, rfl⟩ := exists_addTwo (by omega) hG hG'
        have h3 := (mem_GP.1 hl).1
        rw [addTwo_card] at h3
        exact ⟨d, mem_GP.2 ⟨by omega, hd⟩, rfl⟩
    · rintro (⟨d, hd, rfl⟩ | ⟨hl, -, hc⟩)
      · exact addTwo_mem hn hd
      · exact ⟨hl, hc⟩
  have h3 : Disjoint ((GP (n - 1)).image addTwo) ((GP n).filter fun l => ones l ≤ 1 ∧ ¬ ForciblyConnected l) := by
    refine disjoint_left.2 fun x hx hy => ?_
    obtain ⟨d, -, rfl⟩ := mem_image.1 hx
    have := ones_addTwo d
    have := (mem_filter.1 hy).2.1
    omega
  have h4 := card_filter_add_card_filter_not (s := GP n) ForciblyConnected
  have h5 := congrArg Finset.card h2
  rw [card_union_of_disjoint h3, h1] at h5
  have h6 : F n = ((GP n).filter ForciblyConnected).card := by unfold F; congr
  have h7 : N n = ((GP n).filter fun l => ones l ≤ 1 ∧ ¬ ForciblyConnected l).card := by unfold N; congr
  have h8 : A n = (GP n).card := rfl
  omega

end Forcibly
