import GraphicalPartitionsFormula.Diagrams

/-!
# Partitions with some nonnegative rank

If every successive rank `λ_k - λ'_k` of a partition is negative, all its slacks are nonnegative.
The other partitions of `N` inject into the partitions of `N - 1`: take the least `k` whose rank is
nonnegative, delete the cell `(k, k)` and rearrange the four blocks around it. This gives the
theorem of Erdos and Richmond in the form used in the note, with no hypothesis.
-/

open Finset

namespace GraphicalPartitionsFormula.Diagram

/-- All the successive ranks are negative. -/
def Good (l : YoungDiagram) : Prop := ∀ k, (k, k) ∈ l → l.rowLen k < l.colLen k

theorem slack_of_good {l : YoungDiagram} (h : Good l) (i : ℕ) (hi : (i, i) ∈ l) :
    0 ≤ slack l i := by
  refine sum_nonneg fun k hk => ?_
  have := h k (diag_mono hi (by have := mem_range.1 hk; omega))
  omega

/-- `k` is the least index with nonnegative rank. -/
def FirstBad (l : YoungDiagram) (k : ℕ) : Prop :=
  (k, k) ∈ l ∧ l.colLen k ≤ l.rowLen k ∧ ∀ i < k, l.rowLen i < l.colLen i

theorem exists_firstBad {l : YoungDiagram} (h : ¬ Good l) : ∃ k, FirstBad l k := by
  classical
  have h' : ∃ k, (k, k) ∈ l ∧ l.colLen k ≤ l.rowLen k := by
    unfold Good at h
    push Not at h
    exact h
  refine ⟨Nat.find h', (Nat.find_spec h').1, (Nat.find_spec h').2, fun i hi => ?_⟩
  have h1 := Nat.find_min h' hi
  have h2 := diag_mono (Nat.find_spec h').1 hi.le
  by_contra hc
  exact h1 ⟨h2, by omega⟩

/-- Where a cell of `l` other than `(k, k)` goes. -/
def moveCell (k : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  if c.1 < k ∧ c.2 ≤ k then c
  else if c.2 < k then (c.2, c.1 + 1)
  else if c.1 ≤ k then (c.2 - 1, c.1)
  else (c.1 - 1, c.2 + 1)

/-- Membership in the rearranged diagram. -/
def Moved (l : YoungDiagram) (k i j : ℕ) : Prop :=
  (i < k ∧ j ≤ k) ∨ (i < k ∧ k < j ∧ (j - 1, i) ∈ l) ∨ (k ≤ i ∧ j ≤ k ∧ (j, i + 1) ∈ l) ∨
    (k ≤ i ∧ k < j ∧ (i + 1, j - 1) ∈ l)

theorem moveCell_inj {k : ℕ} {c d : ℕ × ℕ} (hc : c ≠ (k, k)) (hd : d ≠ (k, k))
    (h : moveCell k c = moveCell k d) : c = d := by
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := d
  simp only [ne_eq, Prod.mk.injEq] at hc hd ⊢
  unfold moveCell at h
  simp only at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

variable {l : YoungDiagram} {k : ℕ}

theorem mem_image_move (hk : (k, k) ∈ l) (i j : ℕ) :
    (i, j) ∈ (l.cells.erase (k, k)).image (moveCell k) ↔ Moved l k i j := by
  simp only [mem_image, mem_erase, YoungDiagram.mem_cells, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hne, hm⟩, h⟩
    simp only [ne_eq, Prod.mk.injEq] at hne
    unfold moveCell at h
    simp only at h
    unfold Moved
    split_ifs at h with h1 h2 h3 <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h2, by omega, by simpa using hm⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨by omega, h3, ?_⟩))
      rwa [Nat.sub_add_cancel (by omega)]
    · refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))
      rwa [Nat.sub_add_cancel (by omega), Nat.add_sub_cancel]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨i, j, ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, l.up_left_mem (by omega) h2 hk⟩, ?_⟩
      simp [moveCell, h1, h2]
    · refine ⟨j - 1, i, ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, h3⟩, ?_⟩
      unfold moveCell
      simp only
      rw [if_neg (by omega), if_pos h1, Nat.sub_add_cancel (by omega)]
    · refine ⟨j, i + 1, ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, h3⟩, ?_⟩
      unfold moveCell
      simp only
      rw [if_neg (by omega), if_neg (by omega), if_pos h2, Nat.add_sub_cancel]
    · refine ⟨i + 1, j - 1, ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, h3⟩, ?_⟩
      unfold moveCell
      simp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel,
        Nat.sub_add_cancel (by omega)]

theorem moved_lower (h : FirstBad l k) {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j' ≤ j)
    (hm : Moved l k i j) : Moved l k i' j' := by
  obtain ⟨hk, hb, hg⟩ := h
  unfold Moved at hm ⊢
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · by_cases hc : j' ≤ k
    · exact Or.inl ⟨by omega, hc⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, l.up_left_mem (by omega) hi h3⟩)
  · by_cases hc : i' < k
    · exact Or.inl ⟨hc, by omega⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, l.up_left_mem hj (by omega) h3⟩))
  · by_cases hc : i' < k
    · by_cases hc' : j' ≤ k
      · exact Or.inl ⟨hc, hc'⟩
      · refine Or.inr (Or.inl ⟨hc, by omega, ?_⟩)
        have e1 : (i', j - 1) ∈ l := l.up_left_mem (by omega) le_rfl h3
        have e2 := YoungDiagram.mem_iff_lt_rowLen.1 e1
        have e3 := hg i' hc
        exact YoungDiagram.mem_iff_lt_colLen.2 (by omega)
    · by_cases hc' : j' ≤ k
      · refine Or.inr (Or.inr (Or.inl ⟨by omega, hc', ?_⟩))
        have e1 : (i + 1, k) ∈ l := l.up_left_mem le_rfl (by omega) h3
        have e2 := YoungDiagram.mem_iff_lt_colLen.1 e1
        have e3 : (k, i + 1) ∈ l := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
        exact l.up_left_mem hc' (by omega) e3
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, l.up_left_mem (by omega) (by omega) h3⟩))

/-- The rearranged diagram, with one cell less. -/
def rearr (l : YoungDiagram) (k : ℕ) (h : FirstBad l k) : YoungDiagram where
  cells := (l.cells.erase (k, k)).image (moveCell k)
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hle hm
    have h1 : c ≤ a := hle.1
    have h2 : d ≤ b := hle.2
    rw [mem_coe, mem_image_move h.1] at hm ⊢
    exact moved_lower h h1 h2 hm

theorem mem_rearr (h : FirstBad l k) (i j : ℕ) : (i, j) ∈ rearr l k h ↔ Moved l k i j := by
  rw [← YoungDiagram.mem_cells]
  exact mem_image_move h.1 i j

theorem card_rearr (h : FirstBad l k) : (rearr l k h).card + 1 = l.card := by
  have h0 : (k, k) ∈ l.cells := (YoungDiagram.mem_cells _).2 h.1
  have h1 : (rearr l k h).card = (l.cells.erase (k, k)).card := by
    refine card_image_of_injOn fun c hc d hd hcd => ?_
    exact moveCell_inj (mem_erase.1 hc).1 (mem_erase.1 hd).1 hcd
  rw [h1]
  exact card_erase_add_one h0

theorem eq_of_lt_iff {a b : ℕ} (h : ∀ x, x < a ↔ x < b) : a = b :=
  le_antisymm (by by_contra hc; have := (h b).1 (by omega); omega)
    (by by_contra hc; have := (h a).2 (by omega); omega)

theorem mem_row (l : YoungDiagram) (i j : ℕ) : (i, j) ∈ l ↔ j < l.rowLen i :=
  YoungDiagram.mem_iff_lt_rowLen

theorem mem_col (l : YoungDiagram) (i j : ℕ) : (i, j) ∈ l ↔ i < l.colLen j :=
  YoungDiagram.mem_iff_lt_colLen

/-- Before `k` the new ranks are at least 3. -/
theorem rearr_before (h : FirstBad l k) {i : ℕ} (hi : i < k) :
    (rearr l k h).colLen i + 3 ≤ (rearr l k h).rowLen i := by
  have a1 := (mem_col l k i).1 (l.up_left_mem le_rfl hi.le h.1)
  have a2 := (mem_row l i k).1 (l.up_left_mem hi.le le_rfl h.1)
  have e1 : (rearr l k h).rowLen i = l.colLen i + 1 := by
    refine eq_of_lt_iff fun x => ?_
    rw [← mem_row, mem_rearr]
    unfold Moved
    rw [mem_col l (x - 1) i]
    omega
  have e2 : (rearr l k h).colLen i = l.rowLen i - 1 := by
    refine eq_of_lt_iff fun x => ?_
    rw [← mem_col, mem_rearr]
    unfold Moved
    rw [mem_row l i (x + 1)]
    omega
  have := h.2.2 i hi
  omega

/-- At `k` the new rank is at most 2. -/
theorem rearr_at (h : FirstBad l k) : (rearr l k h).rowLen k ≤ (rearr l k h).colLen k + 2 := by
  have a2 := (mem_row l k k).1 h.1
  have e2 : (rearr l k h).colLen k = l.rowLen k - 1 := by
    refine eq_of_lt_iff fun x => ?_
    rw [← mem_col, mem_rearr]
    unfold Moved
    rw [mem_row l k (x + 1)]
    omega
  by_contra hc
  have h1 : (k, l.rowLen k + 1) ∈ rearr l k h := (mem_row _ _ _).2 (by omega)
  rw [mem_rearr] at h1
  have h3 := l.rowLen_anti k (k + 1) (by omega)
  rcases h1 with h1 | h1 | h1 | ⟨_, _, h1⟩
  · omega
  · omega
  · omega
  · have := (mem_row _ _ _).1 h1
    omega

theorem mem_iff_moved (hk : (k, k) ∈ l) {c : ℕ × ℕ} (hc : c ≠ (k, k)) :
    c ∈ l ↔ moveCell k c ∈ (l.cells.erase (k, k)).image (moveCell k) := by
  constructor
  · intro h
    exact mem_image_of_mem _ (mem_erase.2 ⟨hc, (YoungDiagram.mem_cells _).2 h⟩)
  · intro h
    obtain ⟨d, hd, e⟩ := mem_image.1 h
    obtain rfl := moveCell_inj (mem_erase.1 hd).1 hc e
    exact (YoungDiagram.mem_cells _).1 (mem_erase.1 hd).2

theorem rearr_inj {l' : YoungDiagram} {k' : ℕ} (h : FirstBad l k) (h' : FirstBad l' k')
    (e : rearr l k h = rearr l' k' h') : l = l' := by
  have hk : k = k' := by
    rcases lt_trichotomy k k' with hlt | heq | hlt
    · have a := rearr_at h
      have b := rearr_before h' hlt
      rw [e] at a; omega
    · exact heq
    · have a := rearr_at h'
      have b := rearr_before h hlt
      rw [e] at b; omega
  subst hk
  have e' : (l.cells.erase (k, k)).image (moveCell k) =
      (l'.cells.erase (k, k)).image (moveCell k) := congrArg YoungDiagram.cells e
  ext c
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells]
  by_cases hc : c = (k, k)
  · subst hc; exact ⟨fun _ => h'.1, fun _ => h.1⟩
  · rw [mem_iff_moved h.1 hc, mem_iff_moved h'.1 hc, e']

open Classical in
/-- At most `p(N - 1)` partitions of `N` have a nonnegative rank. -/
theorem parts_le_good (N : ℕ) :
    (Parts N).card ≤ ((Parts N).filter Good).card + (Parts (N - 1)).card := by
  rw [← card_filter_add_card_filter_not (s := Parts N) Good]
  refine Nat.add_le_add_left ?_ _
  have hb : ∀ l ∈ (Parts N).filter (fun l => ¬ Good l), ∃ k, FirstBad l k := fun l hl =>
    exists_firstBad (mem_filter.1 hl).2
  choose! κ hκ using hb
  let f : YoungDiagram → YoungDiagram := fun l => if h : FirstBad l (κ l) then rearr l (κ l) h else l
  have hf : ∀ l (h : FirstBad l (κ l)), f l = rearr l (κ l) h := fun l h => dif_pos h
  refine card_le_card_of_injOn f ?_ ?_
  · intro l hl
    have h := hκ l hl
    have h1 := card_rearr h
    have h2 := mem_Parts.1 (mem_filter.1 hl).1
    rw [mem_coe, hf l h, mem_Parts]
    omega
  · intro l hl l' hl' e
    rw [hf l (hκ l hl), hf l' (hκ l' hl')] at e
    exact rearr_inj _ _ e

end GraphicalPartitionsFormula.Diagram
