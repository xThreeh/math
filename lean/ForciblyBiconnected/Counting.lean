import ForciblyBiconnected.Splitting

/-!
# Counting forcibly connected and forcibly biconnected partitions with a program

`F_eq` and `F2_eq` prove that a short program on lists returns the number of forcibly connected
partitions of `2n` and the number of forcibly biconnected ones. `BiconnectedValues` runs it.
-/

open Finset

namespace Forcibly

/-- The number of forcibly biconnected partitions of `2n`. -/
noncomputable def F2 (n : ℕ) : ℕ := by
  classical exact ((GP n).filter ForciblyBiconnected).card

/-! ### The computation, on lists -/

/-- The Nash-Williams test for a non-increasing list. -/
def chk (w : List ℕ) : Bool :=
  w.sum % 2 == 0 && (List.range w.length).all fun i => decide (w.getD i 0 ≤ i) ||
    decide (((List.range (i + 1)).map fun k => w.getD k 0 + 1).sum ≤
      ((List.range (i + 1)).map fun k => w.countP fun x => decide (k < x)).sum)

/-- All the ways to split a list in two. -/
def splits : List ℕ → List (List ℕ × List ℕ)
  | [] => [([], [])]
  | x :: t => (splits t).flatMap fun s => [(x :: s.1, s.2), (s.1, x :: s.2)]

/-- The non-increasing lists of positive numbers at most `m` with sum `n`; `f` is fuel. -/
def lists : ℕ → ℕ → ℕ → List (List ℕ)
  | _, _, 0 => [[]]
  | 0, _, _ + 1 => []
  | f + 1, m, n + 1 => (List.range (min m (n + 1))).flatMap fun x =>
      (lists f (x + 1) (n - x)).map fun l => (x + 1) :: l

/-- No splitting into two nonempty graphical lists. -/
def conB (w : List ℕ) : Bool :=
  (splits w).all fun s => s.1.isEmpty || s.2.isEmpty || !(chk s.1 && chk s.2)

/-- Insertion in a non-increasing list. -/
def ins (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | x :: t => if x ≤ a then a :: x :: t else x :: ins a t

/-- No part can be cut in two so that the rest splits accordingly. -/
def biB (w : List ℕ) : Bool :=
  decide (3 ≤ w.length) && w.all fun x => (List.range (x - 1)).all fun a =>
    (splits (w.erase x)).all fun s => s.1.isEmpty || s.2.isEmpty ||
      !(chk (ins (a + 1) s.1) && chk (ins (x - 1 - a) s.2))

/-! ### The computation is correct -/

/-- Non-increasing lists of positive numbers. -/
def GoodList (w : List ℕ) : Prop := w.Pairwise (· ≥ ·) ∧ ∀ x ∈ w, 0 < x

theorem parts_eq (μ : YoungDiagram) : parts μ = (μ.rowLens : Multiset ℕ) := by
  rw [parts_def, Fin.univ_val_map, YoungDiagram.rowLens]
  congr 1
  apply List.ext_getElem <;> simp

theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem rowLens_sum (μ : YoungDiagram) : μ.rowLens.sum = μ.card := by
  rw [YoungDiagram.rowLens, list_sum_range, YoungDiagram.card,
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := range (μ.colLen 0))]
  · refine sum_congr rfl fun i _ => ?_
    rw [YoungDiagram.rowLen_eq_card]
    rfl
  · intro c hc
    have hc' : (c.1, c.2) ∈ μ := (YoungDiagram.mem_cells _).1 hc
    exact mem_coe.2 (mem_range.2 (YoungDiagram.mem_iff_lt_colLen.1
      (μ.up_left_mem le_rfl (Nat.zero_le _) hc')))

theorem rowLens_getD (μ : YoungDiagram) (k : ℕ) : μ.rowLens.getD k 0 = μ.rowLen k := by
  by_cases h : k < μ.rowLens.length
  · rw [List.getD_eq_getElem _ _ h, YoungDiagram.get_rowLens]
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    rw [YoungDiagram.length_rowLens] at h
    by_contra h0
    exact h (YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2
      (Nat.pos_of_ne_zero (Ne.symm h0))))

theorem countP_range (p : ℕ → Bool) (n c : ℕ) (hc : c ≤ n) (h : ∀ i, p i = true ↔ i < c) :
    (List.range n).countP p = c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [List.range_add, List.countP_append, List.countP_eq_length.2, List.countP_eq_zero.2,
    List.length_range, Nat.add_zero]
  · intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
    rw [h]
    omega
  · intro a ha
    exact (h a).2 (List.mem_range.1 ha)

theorem rowLens_countP (μ : YoungDiagram) (k : ℕ) :
    μ.rowLens.countP (fun x => decide (k < x)) = μ.colLen k := by
  rw [YoungDiagram.rowLens, List.countP_map]
  refine countP_range _ _ _ (μ.colLen_anti _ _ (Nat.zero_le k)) fun i => ?_
  simp only [Function.comp_apply, decide_eq_true_eq]
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]

theorem slack_nonneg (μ : YoungDiagram) (i : ℕ) : 0 ≤ slack μ i ↔
    ∑ k ∈ range (i + 1), (μ.rowLen k + 1) ≤ ∑ k ∈ range (i + 1), μ.colLen k := by
  have : slack μ i = ((∑ k ∈ range (i + 1), μ.colLen k : ℕ) : ℤ)
      - ((∑ k ∈ range (i + 1), (μ.rowLen k + 1) : ℕ) : ℤ) := by
    rw [slack]
    push_cast
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [this]
  omega

theorem graphical_iff (μ : YoungDiagram) : Graphical μ ↔ chk μ.rowLens = true := by
  have key : (∀ i, (i, i) ∈ μ → 0 ≤ slack μ i) ↔
      ((List.range μ.rowLens.length).all fun i => decide (μ.rowLens.getD i 0 ≤ i) ||
        decide (((List.range (i + 1)).map fun k => μ.rowLens.getD k 0 + 1).sum ≤
          ((List.range (i + 1)).map fun k =>
            μ.rowLens.countP fun x => decide (k < x)).sum)) = true := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
      list_sum_range, rowLens_getD, rowLens_countP, slack_nonneg, YoungDiagram.length_rowLens]
    constructor
    · intro h i _
      by_cases hi : μ.rowLen i ≤ i
      · exact Or.inl hi
      · exact Or.inr (h i (YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 hi)))
    · intro h i hi
      refine (h i ?_).resolve_left (not_le.2 (YoungDiagram.mem_iff_lt_rowLen.1 hi))
      exact YoungDiagram.mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le _) hi)
  unfold chk
  rw [Bool.and_eq_true, ← key, beq_iff_eq, ← Nat.even_iff, rowLens_sum]
  constructor
  · intro h
    have he : Even μ.card := by
      have := grM_even (grM_parts.2 h)
      rwa [parts_eq, Multiset.sum_coe, rowLens_sum] at this
    exact ⟨he, (nashWilliams μ he).1 h⟩
  · exact fun h => (nashWilliams μ h.1).2 h.2

theorem grM_list {w : List ℕ} (h : GoodList w) : GrM (w : Multiset ℕ) ↔ chk w = true := by
  have h1 := YoungDiagram.rowLens_ofRowLens_eq_self (hw := h.1.sortedGE) h.2
  have h2 := graphical_iff (YoungDiagram.ofRowLens w h.1.sortedGE)
  rwa [← grM_parts, parts_eq, h1] at h2

theorem good_rowLens (μ : YoungDiagram) : GoodList μ.rowLens :=
  ⟨μ.rowLens_sorted.pairwise, μ.pos_of_mem_rowLens⟩

theorem splits_sound {w : List ℕ} : ∀ s ∈ splits w,
    s.1.Sublist w ∧ s.2.Sublist w ∧ (s.1 : Multiset ℕ) + (s.2 : Multiset ℕ) = w := by
  induction w with
  | nil => intro s hs; simp only [splits, List.mem_singleton] at hs; subst hs; simp
  | cons x t ih =>
    intro s hs
    simp only [splits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain ⟨r, hr, rfl | rfl⟩ := hs <;> obtain ⟨h1, h2, h3⟩ := ih r hr
    · exact ⟨h1.cons_cons x, h2.cons x, by
        rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.cons_add, h3]⟩
    · exact ⟨h1.cons x, h2.cons_cons x, by
        rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.add_cons, h3]⟩

theorem splits_complete {w : List ℕ} : ∀ {A B : Multiset ℕ}, A + B = w →
    ∃ s ∈ splits w, (s.1 : Multiset ℕ) = A ∧ (s.2 : Multiset ℕ) = B := by
  induction w with
  | nil =>
    intro A B h
    have h' : A + B = 0 := h
    obtain ⟨rfl, rfl⟩ := add_eq_zero.1 h'
    exact ⟨([], []), by simp [splits], rfl, rfl⟩
  | cons x t ih =>
    intro A B h
    rw [← Multiset.cons_coe] at h
    have hx : x ∈ A + B := h ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.1 hx with hx | hx <;> obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem hx
    · rw [Multiset.cons_add, Multiset.cons_inj_right] at h
      obtain ⟨s, hs, h1, h2⟩ := ih h
      refine ⟨(x :: s.1, s.2), ?_, by rw [← h1]; rfl, h2⟩
      simp only [splits, List.mem_flatMap]
      exact ⟨s, hs, by simp⟩
    · rw [Multiset.add_cons, Multiset.cons_inj_right] at h
      obtain ⟨s, hs, h1, h2⟩ := ih h
      refine ⟨(s.1, x :: s.2), ?_, h1, by rw [← h2]; rfl⟩
      simp only [splits, List.mem_flatMap]
      exact ⟨s, hs, by simp⟩

theorem GoodList.sublist {v w : List ℕ} (h : GoodList w) (hv : v.Sublist w) : GoodList v :=
  ⟨h.1.sublist hv, fun x hx => h.2 x (hv.subset hx)⟩

theorem ins_coe (a : ℕ) (w : List ℕ) : (ins a w : Multiset ℕ) = a ::ₘ (w : Multiset ℕ) := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    unfold ins
    split_ifs
    · rfl
    · rw [← Multiset.cons_coe, ih, Multiset.cons_swap]; rfl

theorem ins_good {a : ℕ} (ha : 0 < a) {w : List ℕ} (h : GoodList w) : GoodList (ins a w) := by
  have hm : ∀ {t : List ℕ} {y}, y ∈ ins a t ↔ y = a ∨ y ∈ t := by
    intro t y
    rw [← Multiset.mem_coe, ins_coe, Multiset.mem_cons, Multiset.mem_coe]
  refine ⟨?_, fun y hy => (hm.1 hy).elim (fun e => e ▸ ha) (h.2 y)⟩
  have h1 := h.1
  clear h
  induction w with
  | nil => exact List.pairwise_singleton _ _
  | cons x t ih =>
    have h2 := List.pairwise_cons.1 h1
    unfold ins
    split_ifs with hx
    · refine List.pairwise_cons.2 ⟨fun y hy => ?_, h1⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact (h2.1 y hy).trans hx
    · refine List.pairwise_cons.2 ⟨fun y hy => ?_, ih h2.2⟩
      rcases hm.1 hy with rfl | hy
      · exact (not_le.1 hx).le
      · exact h2.1 y hy

theorem conB_iff {w : List ℕ} (h : GoodList w) : conB w = true ↔
    ¬ ∃ A B : Multiset ℕ, A ≠ 0 ∧ B ≠ 0 ∧ A + B = w ∧ GrM A ∧ GrM B := by
  unfold conB
  rw [List.all_eq_true]
  constructor
  · rintro h1 ⟨A, B, hA0, hB0, hs, hA, hB⟩
    obtain ⟨s, hm, rfl, rfl⟩ := splits_complete hs
    obtain ⟨g1, g2, _⟩ := splits_sound s hm
    have := h1 s hm
    rw [(grM_list (h.sublist g1)).1 hA, (grM_list (h.sublist g2)).1 hB] at this
    simp only [Bool.and_self, Bool.not_true, Bool.or_false, Bool.or_eq_true, List.isEmpty_iff] at this
    exact this.elim (fun e => hA0 (by rw [e]; rfl)) fun e => hB0 (by rw [e]; rfl)
  · intro h1 s hs
    obtain ⟨g1, g2, g3⟩ := splits_sound s hs
    by_contra hc
    simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true', Bool.and_eq_false_iff, not_or,
      Bool.not_eq_false] at hc
    exact h1 ⟨_, _, fun e => hc.1.1 (Multiset.coe_eq_zero _ |>.1 e),
      fun e => hc.1.2 (Multiset.coe_eq_zero _ |>.1 e), g3,
      (grM_list (h.sublist g1)).2 hc.2.1, (grM_list (h.sublist g2)).2 hc.2.2⟩

theorem biB_iff {w : List ℕ} (h : GoodList w) (h3 : 3 ≤ w.length) : biB w = true ↔
    ¬ ∃ (a b : ℕ) (A B : Multiset ℕ), 1 ≤ a ∧ 1 ≤ b ∧ A ≠ 0 ∧ B ≠ 0 ∧
      (a + b) ::ₘ (A + B) = w ∧ GrM (a ::ₘ A) ∧ GrM (b ::ₘ B) := by
  unfold biB
  rw [decide_eq_true h3, Bool.true_and, List.all_eq_true]
  constructor
  · rintro h1 ⟨a, b, A, B, ha, hb, hA0, hB0, hs, hA, hB⟩
    have hx : a + b ∈ w := by
      rw [← Multiset.mem_coe, ← hs]
      exact Multiset.mem_cons_self _ _
    have he : A + B = (w.erase (a + b) : List ℕ) := by
      rw [← Multiset.coe_erase, ← hs, Multiset.erase_cons_head]
    have h2 := h1 _ hx
    rw [List.all_eq_true] at h2
    have h4 := h2 (a - 1) (List.mem_range.2 (by omega))
    rw [List.all_eq_true] at h4
    obtain ⟨s, hm, rfl, rfl⟩ := splits_complete he
    obtain ⟨g1, g2, _⟩ := splits_sound s hm
    have hw := h.sublist (List.erase_sublist (a := a + b) (l := w))
    have := h4 s hm
    rw [show a - 1 + 1 = a by omega, show a + b - 1 - (a - 1) = b by omega] at this
    rw [← ins_coe, grM_list (ins_good ha (hw.sublist g1))] at hA
    rw [← ins_coe, grM_list (ins_good hb (hw.sublist g2))] at hB
    rw [hA, hB] at this
    simp only [Bool.and_self, Bool.not_true, Bool.or_false, Bool.or_eq_true, List.isEmpty_iff] at this
    exact this.elim (fun e => hA0 (by rw [e]; rfl)) fun e => hB0 (by rw [e]; rfl)
  · intro h1 x hx
    rw [List.all_eq_true]
    intro a ha
    rw [List.all_eq_true]
    intro s hs
    rw [List.mem_range] at ha
    have hb : 0 < x - 1 - a := by omega
    obtain ⟨g1, g2, g3⟩ := splits_sound s hs
    have hw := h.sublist (List.erase_sublist (a := x) (l := w))
    by_contra hc
    simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true', Bool.and_eq_false_iff, not_or,
      Bool.not_eq_false] at hc
    refine h1 ⟨a + 1, x - 1 - a, _, _, by omega, by omega,
      fun e => hc.1.1 (Multiset.coe_eq_zero _ |>.1 e),
      fun e => hc.1.2 (Multiset.coe_eq_zero _ |>.1 e), ?_, ?_, ?_⟩
    · rw [g3, show a + 1 + (x - 1 - a) = x by omega, ← Multiset.coe_erase]
      exact Multiset.cons_erase (Multiset.mem_coe.2 hx)
    · rw [← ins_coe]
      exact (grM_list (ins_good (Nat.succ_pos a) (hw.sublist g1))).2 hc.2.1
    · rw [← ins_coe]
      exact (grM_list (ins_good hb (hw.sublist g2))).2 hc.2.2

theorem mem_lists : ∀ (f m n : ℕ) (w : List ℕ), GoodList w → (∀ x ∈ w, x ≤ m) → w.sum = n → n ≤ f →
    w ∈ lists f m n := by
  intro f
  induction f with
  | zero =>
    intro m n w h _ hs hn
    obtain rfl : n = 0 := by omega
    cases w with
    | nil => simp [lists]
    | cons x t =>
      have := h.2 x (List.mem_cons_self ..)
      rw [List.sum_cons] at hs
      omega
  | succ f ih =>
    intro m n w h hm hs hn
    cases w with
    | nil => obtain rfl : n = 0 := hs.symm; simp [lists]
    | cons x t =>
      have h0 := h.2 x (List.mem_cons_self ..)
      have h1 := hm x (List.mem_cons_self ..)
      rw [List.sum_cons] at hs
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [lists, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨y, by omega, t, ?_, rfl⟩
      exact ih _ _ t (h.sublist (List.sublist_cons_self _ _)) (List.pairwise_cons.1 h.1).1
        (by omega) (by omega)

theorem card_eq (n : ℕ) (P : YoungDiagram → Prop) [DecidablePred P] (c : List ℕ → Bool)
    (hP : ∀ μ ∈ Parts (2 * n), P μ ↔ c μ.rowLens = true)
    (hg : ∀ w ∈ lists (2 * n) (2 * n) (2 * n),
      w.Pairwise (· ≥ ·) ∧ (∀ x ∈ w, 0 < x) ∧ w.sum = 2 * n)
    (hd : (lists (2 * n) (2 * n) (2 * n)).Nodup) :
    ((Parts (2 * n)).filter P).card = ((lists (2 * n) (2 * n) (2 * n)).filter c).length := by
  rw [← List.toFinset_card_of_nodup (hd.filter _)]
  refine card_bij (fun μ _ => μ.rowLens) ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := mem_filter.1 hμ
    have hs : μ.rowLens.sum = 2 * n := (rowLens_sum μ).trans (mem_Parts.1 h1)
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨mem_lists _ _ _ _ (good_rowLens μ) (fun x hx => hs ▸ List.le_sum_of_mem hx) hs le_rfl,
      (hP μ h1).1 h2⟩
  · intro μ _ ν _ h
    rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := μ),
      ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := ν)]
    congr 1
  · intro w hw
    rw [List.mem_toFinset, List.mem_filter] at hw
    obtain ⟨g1, g2, g3⟩ := hg w hw.1
    have h1 := YoungDiagram.rowLens_ofRowLens_eq_self (hw := g1.sortedGE) g2
    have h2 : YoungDiagram.ofRowLens w g1.sortedGE ∈ Parts (2 * n) := by
      rw [mem_Parts, ← rowLens_sum, h1, g3]
    exact ⟨_, mem_filter.2 ⟨h2, (hP _ h2).2 (h1.symm ▸ hw.2)⟩, h1⟩

theorem forciblyConnected_iff_conB {μ : YoungDiagram} (h : 0 < μ.card) :
    ForciblyConnected μ ↔ conB μ.rowLens = true := by
  have h0 : 0 < μ.colLen 0 := by
    obtain ⟨c, hc⟩ := card_pos.1 h
    have hc' : (c.1, c.2) ∈ μ := (YoungDiagram.mem_cells _).1 hc
    exact (Nat.zero_le _).trans_lt (YoungDiagram.mem_iff_lt_colLen.1
      (μ.up_left_mem le_rfl (Nat.zero_le _) hc'))
  rw [forciblyConnected_iff h0, conB_iff (good_rowLens μ), parts_eq]

theorem F_eq (n : ℕ) (hn : 0 < n)
    (hg : ∀ w ∈ lists (2 * n) (2 * n) (2 * n),
      w.Pairwise (· ≥ ·) ∧ (∀ x ∈ w, 0 < x) ∧ w.sum = 2 * n)
    (hd : (lists (2 * n) (2 * n) (2 * n)).Nodup) :
    F n = ((lists (2 * n) (2 * n) (2 * n)).filter fun w => chk w && conB w).length := by
  classical
  rw [← card_eq n (fun μ => Graphical μ ∧ ForciblyConnected μ) _ (fun μ hμ => ?_) hg hd]
  · rw [F, GP, filter_filter]
  · rw [Bool.and_eq_true, ← graphical_iff,
      ← forciblyConnected_iff_conB (by rw [mem_Parts.1 hμ]; omega)]

theorem F2_eq (n : ℕ) (hn : 0 < n)
    (hg : ∀ w ∈ lists (2 * n) (2 * n) (2 * n),
      w.Pairwise (· ≥ ·) ∧ (∀ x ∈ w, 0 < x) ∧ w.sum = 2 * n)
    (hd : (lists (2 * n) (2 * n) (2 * n)).Nodup) :
    F2 n = ((lists (2 * n) (2 * n) (2 * n)).filter fun w => (chk w && conB w) && biB w).length := by
  classical
  rw [← card_eq n (fun μ => Graphical μ ∧ ForciblyBiconnected μ) _ (fun μ hμ => ?_) hg hd]
  · rw [F2, GP, filter_filter]
  · rw [Bool.and_eq_true, Bool.and_eq_true, ← graphical_iff,
      ← forciblyConnected_iff_conB (by rw [mem_Parts.1 hμ]; omega), and_assoc]
    refine and_congr_right fun hG => ?_
    by_cases h3 : 3 ≤ μ.colLen 0
    · rw [forciblyBiconnected_iff h3, biB_iff (good_rowLens μ) (by simpa using h3), parts_eq]
    · constructor
      · intro h
        obtain ⟨G, hG⟩ := hG
        have := (h G hG).1
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
        exact (h3 this).elim
      · intro h
        have := h.2
        unfold biB at this
        rw [Bool.and_eq_true, decide_eq_true_eq, YoungDiagram.length_rowLens] at this
        exact (h3 this.1).elim

end Forcibly
