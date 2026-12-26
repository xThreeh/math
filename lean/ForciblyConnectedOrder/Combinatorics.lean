import Mathlib

/-!
# Critical graphical partitions: the combinatorial half

Partitions are Young diagrams, `rowLen i` is the part with index `i` (from 0) and `colLen k`
the conjugate part. Graphical and forcibly connected are defined with simple graphs.
The Nash-Williams form of the Erdos-Gallai theorem (`NashWilliams`) appears here as a hypothesis.
It is proved in `ErdosGallai`, so the final theorems do not assume it.
-/

open Finset

namespace Forcibly

/-- `G` has the parts of `μ` as its degrees (no isolated vertices, since rows below `colLen 0` are positive). -/
def Realizes (μ : YoungDiagram) (G : SimpleGraph (Fin (μ.colLen 0))) : Prop :=
  ∀ v, (G.neighborSet v).ncard = μ.rowLen v

/-- `μ` is the degree sequence of a simple graph without isolated vertices. -/
def Graphical (μ : YoungDiagram) : Prop := ∃ G, Realizes μ G

/-- Every simple graph with degree sequence `μ` is connected. -/
def ForciblyConnected (μ : YoungDiagram) : Prop := ∀ G, Realizes μ G → G.Connected

/-- The slack `S_{i+1}`: sum over the first `i+1` indices of `λ'_k - λ_k - 1`. -/
def slack (μ : YoungDiagram) (i : ℕ) : ℤ :=
  ∑ k ∈ range (i + 1), ((μ.colLen k : ℤ) - μ.rowLen k - 1)

/-- The Nash-Williams form of the Erdos-Gallai theorem (Rousseau and Ali 1995).
Proved in `ErdosGallai`.
`(i, i) ∈ μ` says that `i + 1` is at most the side of the Durfee square. -/
def NashWilliams : Prop :=
  ∀ μ : YoungDiagram, Even μ.card → (Graphical μ ↔ ∀ i, (i, i) ∈ μ → 0 ≤ slack μ i)

/-! ### Diagrams from rows -/

theorem ext_row {μ ν : YoungDiagram} (h : ∀ i, μ.rowLen i = ν.rowLen i) : μ = ν := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen, h]

theorem row_col (μ : YoungDiagram) (i k : ℕ) : k < μ.rowLen i ↔ i < μ.colLen k := by
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]

/-- The diagram with row lengths `f 0 ≥ f 1 ≥ ...`, zero from `M` on. -/
def ofRows (f : ℕ → ℕ) (hf : Antitone f) (M : ℕ) : YoungDiagram where
  cells := (range M ×ˢ range (f 0)).filter fun c => c.2 < f c.1
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hle h
    have h1 : c ≤ a := hle.1
    have h2 : d ≤ b := hle.2
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h ⊢
    have := hf h1
    omega

theorem rowLen_ofRows (f : ℕ → ℕ) (hf : Antitone f) (M : ℕ) (hM : ∀ i, M ≤ i → f i = 0) (i : ℕ) :
    (ofRows f hf M).rowLen i = f i := by
  have key : ∀ k, k < (ofRows f hf M).rowLen i ↔ k < f i := by
    intro k
    rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells]
    simp only [ofRows, mem_filter, mem_product, mem_range]
    have := hf (Nat.zero_le i)
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨?_, by omega⟩, h⟩
      by_contra hc
      have := hM i (by omega)
      omega
  exact le_antisymm (by by_contra h; have := (key (f i)).1 (by omega); omega)
    (by by_contra h; have := (key ((ofRows f hf M).rowLen i)).2 (by omega); omega)

theorem card_eq_sum (μ : YoungDiagram) (M : ℕ) (hM : μ.colLen 0 ≤ M) :
    μ.card = ∑ i ∈ range M, μ.rowLen i := by
  have : μ.cells = (range M).biUnion fun i => μ.row i := by
    ext ⟨a, b⟩
    simp only [mem_biUnion, mem_range, YoungDiagram.mem_row_iff, YoungDiagram.mem_cells]
    constructor
    · intro h
      refine ⟨a, ?_, h, rfl⟩
      have := YoungDiagram.mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le b) h)
      omega
    · rintro ⟨_, _, h, _⟩
      exact h
  rw [YoungDiagram.card, this, card_biUnion]
  · exact sum_congr rfl fun i _ => (YoungDiagram.rowLen_eq_card μ).symm
  · intro i _ j _ hij
    refine disjoint_left.2 fun c hc hd => hij ?_
    rw [← (YoungDiagram.mem_row_iff.1 hc).2, (YoungDiagram.mem_row_iff.1 hd).2]

theorem row_zero_iff (μ : YoungDiagram) (i : ℕ) : μ.rowLen i = 0 ↔ μ.colLen 0 ≤ i := by
  have := row_col μ i 0
  omega

/-! ### Moving cells from row `j` to new parts equal to 1 -/

/-- Rows after taking `a` cells from row `j` and adding `b` parts equal to 1. -/
def opRow (μ : YoungDiagram) (j a b i : ℕ) : ℕ :=
  if i < μ.colLen 0 then (if i = j then μ.rowLen i - a else μ.rowLen i)
  else if i < μ.colLen 0 + b then 1 else 0

theorem opRow_anti (μ : YoungDiagram) (j a b : ℕ) (h1 : μ.rowLen (j + 1) + a ≤ μ.rowLen j)
    (h2 : j < μ.colLen 0 → a < μ.rowLen j) : Antitone (opRow μ j a b) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have e1 := μ.rowLen_anti i (i + 1) (by omega)
  have e2 := row_col μ i 0
  have e3 := row_col μ (i + 1) 0
  unfold opRow
  by_cases hij : i = j
  · subst hij
    split_ifs <;> omega
  · by_cases hij' : i + 1 = j
    · subst hij'
      split_ifs <;> omega
    · split_ifs <;> omega

/-- The operation on diagrams (junk value `μ` when the rows would not stay in order). -/
def op (μ : YoungDiagram) (j a b : ℕ) : YoungDiagram :=
  if h : μ.rowLen (j + 1) + a ≤ μ.rowLen j ∧ (j < μ.colLen 0 → a < μ.rowLen j) then
    ofRows (opRow μ j a b) (opRow_anti μ j a b h.1 h.2) (μ.colLen 0 + b)
  else μ

theorem rowLen_op (μ : YoungDiagram) (j a b : ℕ) (h1 : μ.rowLen (j + 1) + a ≤ μ.rowLen j)
    (h2 : j < μ.colLen 0 → a < μ.rowLen j) (i : ℕ) : (op μ j a b).rowLen i = opRow μ j a b i := by
  rw [op, dif_pos ⟨h1, h2⟩]
  refine rowLen_ofRows _ _ _ (fun i hi => ?_) i
  unfold opRow
  split_ifs <;> omega

theorem colLen_zero_op (μ : YoungDiagram) (j a b : ℕ) (h1 : μ.rowLen (j + 1) + a ≤ μ.rowLen j)
    (h2 : j < μ.colLen 0 → a < μ.rowLen j) : (op μ j a b).colLen 0 = μ.colLen 0 + b := by
  have key : ∀ i, i < (op μ j a b).colLen 0 ↔ i < μ.colLen 0 + b := by
    intro i
    rw [← row_col, rowLen_op μ j a b h1 h2]
    have e2 := row_col μ i 0
    unfold opRow
    split_ifs with h3 h4
    · subst h4; have := h2 h3; omega
    · omega
    · omega
    · omega
  have a1 := key ((op μ j a b).colLen 0)
  have a2 := key (μ.colLen 0 + b)
  omega

theorem card_op (μ : YoungDiagram) (j a b : ℕ) (h1 : μ.rowLen (j + 1) + a ≤ μ.rowLen j)
    (h2 : j < μ.colLen 0 → a < μ.rowLen j) (h3 : j < μ.colLen 0 ∨ a = 0) :
    (op μ j a b).card + a = μ.card + b := by
  rw [card_eq_sum (op μ j a b) _ (colLen_zero_op μ j a b h1 h2).le, card_eq_sum μ _ le_rfl,
    sum_range_add]
  have e1 : ∑ i ∈ range b, (op μ j a b).rowLen (μ.colLen 0 + i) = b := by
    rw [sum_congr rfl (g := fun _ => 1)]
    · simp
    · intro i hi
      rw [rowLen_op μ j a b h1 h2]
      have := mem_range.1 hi
      unfold opRow
      split_ifs <;> omega
  have e2 : ∑ i ∈ range (μ.colLen 0), (op μ j a b).rowLen i + a
      = ∑ i ∈ range (μ.colLen 0), μ.rowLen i := by
    have hr : ∀ i ∈ range (μ.colLen 0),
        (op μ j a b).rowLen i + (if i = j then a else 0) = μ.rowLen i := by
      intro i hi
      have := mem_range.1 hi
      rw [rowLen_op μ j a b h1 h2]
      unfold opRow
      by_cases hij : i = j
      · subst hij; split_ifs <;> omega
      · split_ifs <;> omega
    rw [← sum_congr rfl hr, sum_add_distrib, sum_ite_eq']
    rcases h3 with h3 | h3
    · simp [h3]
    · simp [h3]
  omega

/-! ### Lemma 2 -/

section Lemma2
variable {l : YoungDiagram} {j t : ℕ}

theorem legal (hj : (j + 1, j + 1) ∈ l) (ht : l.rowLen (j + 1) + 2 * t ≤ l.rowLen j) :
    j < l.colLen 0 → 2 * t < l.rowLen j := by
  have := YoungDiagram.mem_iff_lt_rowLen.1 hj
  omega

theorem op_diag (hj : (j + 1, j + 1) ∈ l) (ht : l.rowLen (j + 1) + 2 * t ≤ l.rowLen j) (i : ℕ) :
    (i, i) ∈ op l j (2 * t) (2 * t) ↔ (i, i) ∈ l := by
  have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hj
  have h2 := row_col l (j + 1) 0
  have h3 := row_col l i 0
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    rowLen_op _ _ _ _ ht (legal hj ht)]
  unfold opRow
  by_cases hij : i = j
  · subst hij; split_ifs <;> omega
  · split_ifs <;> omega

theorem op_row_diag (hj : (j + 1, j + 1) ∈ l) (ht : l.rowLen (j + 1) + 2 * t ≤ l.rowLen j)
    {i : ℕ} (hi : (i, i) ∈ l) :
    (op l j (2 * t) (2 * t)).rowLen i = l.rowLen i - if i = j then 2 * t else 0 := by
  have h3 := row_col l i 0
  have h4 := YoungDiagram.mem_iff_lt_rowLen.1 hi
  rw [rowLen_op _ _ _ _ ht (legal hj ht)]
  unfold opRow
  split_ifs <;> omega

/-- Of the columns that meet the Durfee square only the first one changes. -/
theorem op_col_diag (hj : (j + 1, j + 1) ∈ l) (ht : l.rowLen (j + 1) + 2 * t ≤ l.rowLen j)
    {k : ℕ} (hk : (k, k) ∈ l) (hk0 : k ≠ 0) :
    (op l j (2 * t) (2 * t)).colLen k = l.colLen k := by
  have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hj
  have hk' := YoungDiagram.mem_iff_lt_rowLen.1 hk
  have hkj : k < l.rowLen (j + 1) := by
    rcases le_total k (j + 1) with h | h
    · omega
    · have := l.rowLen_anti (j + 1) k h
      omega
  have key : ∀ i, i < (op l j (2 * t) (2 * t)).colLen k ↔ i < l.colLen k := by
    intro i
    have h3 := row_col l i 0
    rw [← row_col, ← row_col, rowLen_op _ _ _ _ ht (legal hj ht)]
    unfold opRow
    by_cases hij : i = j
    · subst hij; split_ifs <;> omega
    · split_ifs <;> omega
  have a1 := key ((op l j (2 * t) (2 * t)).colLen k)
  have a2 := key (l.colLen k)
  omega

theorem diag_mono {μ : YoungDiagram} {i k : ℕ} (h : (i, i) ∈ μ) (hk : k ≤ i) : (k, k) ∈ μ :=
  μ.up_left_mem hk hk h

/-- Equation (1) of the note. -/
theorem slack_op (hj : (j + 1, j + 1) ∈ l) (ht : l.rowLen (j + 1) + 2 * t ≤ l.rowLen j)
    {i : ℕ} (hi : (i, i) ∈ l) :
    slack (op l j (2 * t) (2 * t)) i = slack l i + 2 * t + if j ≤ i then 2 * (t : ℤ) else 0 := by
  have hterm : ∀ k ∈ range (i + 1),
      (((op l j (2 * t) (2 * t)).colLen k : ℤ) - (op l j (2 * t) (2 * t)).rowLen k - 1)
      = ((l.colLen k : ℤ) - l.rowLen k - 1) + ((if k = 0 then 2 * (t : ℤ) else 0)
        + (if k = j then 2 * (t : ℤ) else 0)) := by
    intro k hk
    have hkd := diag_mono hi (Nat.lt_succ_iff.1 (mem_range.1 hk))
    rw [op_row_diag hj ht hkd]
    have hc : (op l j (2 * t) (2 * t)).colLen k = l.colLen k + if k = 0 then 2 * t else 0 := by
      split_ifs with h
      · subst h; exact colLen_zero_op _ _ _ _ ht (legal hj ht)
      · exact op_col_diag hj ht hkd h
    rw [hc]
    by_cases h0 : k = j
    · subst h0
      simp only [if_true]
      split_ifs <;> push_cast <;> omega
    · simp only [h0, if_false]
      split_ifs <;> push_cast <;> omega
  unfold slack
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_range, Nat.lt_succ_iff, Nat.zero_le, if_true]
  ring

/-- Lemma 2, first part: the image is graphical and has the same size. -/
theorem op_graphical (NW : NashWilliams) (he : Even l.card) (hg : Graphical l)
    (hj : (j + 1, j + 1) ∈ l) (ht : l.rowLen (j + 1) + 2 * t ≤ l.rowLen j) :
    Graphical (op l j (2 * t) (2 * t)) ∧ (op l j (2 * t) (2 * t)).card = l.card := by
  have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hj
  have hc : (op l j (2 * t) (2 * t)).card = l.card := by
    have h2 := row_col l j 0
    have := card_op l j (2 * t) (2 * t) ht (legal hj ht) (Or.inl (by omega))
    omega
  refine ⟨(NW _ (hc ▸ he)).2 fun i hi => ?_, hc⟩
  have hi' := (op_diag hj ht i).1 hi
  rw [slack_op hj ht hi']
  have := (NW l he).1 hg i hi'
  split_ifs <;> omega

/-- `j`, `t` and the image determine the partition. -/
theorem op_inj {l' : YoungDiagram} (hj : (j + 1, j + 1) ∈ l) (hj' : (j + 1, j + 1) ∈ l')
    (ht : l.rowLen (j + 1) + 2 * t ≤ l.rowLen j) (ht' : l'.rowLen (j + 1) + 2 * t ≤ l'.rowLen j)
    (h : op l j (2 * t) (2 * t) = op l' j (2 * t) (2 * t)) : l = l' := by
  have hL : l.colLen 0 = l'.colLen 0 := by
    have h1 := colLen_zero_op l j (2 * t) (2 * t) ht (legal hj ht)
    have h2 := colLen_zero_op l' j (2 * t) (2 * t) ht' (legal hj' ht')
    rw [h] at h1
    omega
  refine ext_row fun i => ?_
  have h1 := rowLen_op l j (2 * t) (2 * t) ht (legal hj ht) i
  have h2 := rowLen_op l' j (2 * t) (2 * t) ht' (legal hj' ht') i
  rw [h, h2] at h1
  have z1 := row_zero_iff l i
  have z2 := row_zero_iff l' i
  unfold opRow at h1
  by_cases hij : i = j
  · subst hij
    split_ifs at h1 <;> omega
  · split_ifs at h1 <;> omega

/-- Type (I): at most one part equal to 1. -/
def TypeI (μ : YoungDiagram) : Prop := μ.colLen 0 < μ.colLen 1 + 2

/-- Type (II), the property used: some slack is at most 1. -/
def TypeII (μ : YoungDiagram) : Prop := ∃ i, (i, i) ∈ μ ∧ slack μ i ≤ 1

theorem t_unique_I {l' : YoungDiagram} {t' : ℕ} (hj : (j + 1, j + 1) ∈ l) (hj' : (j + 1, j + 1) ∈ l')
    (ht : l.rowLen (j + 1) + 2 * t ≤ l.rowLen j) (ht' : l'.rowLen (j + 1) + 2 * t' ≤ l'.rowLen j)
    (h1 : TypeI l) (h1' : TypeI l') (h : op l j (2 * t) (2 * t) = op l' j (2 * t') (2 * t')) :
    t = t' := by
  have a1 := colLen_zero_op l j (2 * t) (2 * t) ht (legal hj ht)
  have a2 := colLen_zero_op l' j (2 * t') (2 * t') ht' (legal hj' ht')
  have b1 := op_col_diag hj ht (diag_mono (k := 1) hj (by omega)) one_ne_zero
  have b2 := op_col_diag hj' ht' (diag_mono (k := 1) hj' (by omega)) one_ne_zero
  rw [h] at a1 b1
  have c1 := l.colLen_anti 0 1 (by omega)
  have c2 := l'.colLen_anti 0 1 (by omega)
  unfold TypeI at h1 h1'
  omega

theorem t_le_II {l' : YoungDiagram} {t' : ℕ} (hj : (j + 1, j + 1) ∈ l) (hj' : (j + 1, j + 1) ∈ l')
    (ht : l.rowLen (j + 1) + 2 * t ≤ l.rowLen j) (ht' : l'.rowLen (j + 1) + 2 * t' ≤ l'.rowLen j)
    (h1 : TypeII l) (hs : ∀ i, (i, i) ∈ l' → 0 ≤ slack l' i)
    (h : op l j (2 * t) (2 * t) = op l' j (2 * t') (2 * t')) : t' ≤ t := by
  obtain ⟨i, hi, hi1⟩ := h1
  have hi' : (i, i) ∈ l' := by rw [← op_diag hj' ht', ← h, op_diag hj ht]; exact hi
  have a1 := slack_op hj ht hi
  have a2 := slack_op hj' ht' hi'
  have a3 := hs i hi'
  rw [h, a2] at a1
  split_ifs at a1 <;> omega

end Lemma2

/-! ### Counting -/

/-- Partitions of `N`, as a finite set of diagrams. -/
theorem finite_card (N : ℕ) : {μ : YoungDiagram | μ.card = N}.Finite := by
  refine Set.Finite.of_finite_image (f := YoungDiagram.cells)
    ((Finset.finite_toSet (range N ×ˢ range N).powerset).subset ?_) ?_
  · rintro _ ⟨μ, hμ, rfl⟩
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    rintro ⟨a, b⟩ hab
    have h1 : a < μ.colLen b := YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_cells _ |>.1 hab)
    have h2 : b < μ.rowLen a := YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_cells _ |>.1 hab)
    have h3 : μ.colLen b ≤ μ.card := by
      rw [YoungDiagram.colLen_eq_card]; exact card_le_card (filter_subset _ _)
    have h4 : μ.rowLen a ≤ μ.card := by
      rw [YoungDiagram.rowLen_eq_card]; exact card_le_card (filter_subset _ _)
    have h5 : μ.card = N := hμ
    simp only [mem_product, mem_range]
    omega
  · intro μ _ ν _ h
    exact YoungDiagram.ext h

open Classical in
/-- The partitions of `N`. -/
noncomputable def Parts (N : ℕ) : Finset YoungDiagram := (finite_card N).toFinset

theorem mem_Parts {N : ℕ} {μ : YoungDiagram} : μ ∈ Parts N ↔ μ.card = N := by
  simp [Parts]

open Classical in
/-- The graphical partitions of `2n`. -/
noncomputable def GP (n : ℕ) : Finset YoungDiagram := (Parts (2 * n)).filter Graphical

open Classical in
/-- `A n`: the number of graphical partitions of `2n`. -/
noncomputable def A (n : ℕ) : ℕ := (GP n).card

open Classical in
/-- `F n`: the number of those that are forcibly connected. -/
noncomputable def F (n : ℕ) : ℕ := ((GP n).filter ForciblyConnected).card

theorem mem_GP {n : ℕ} {μ : YoungDiagram} : μ ∈ GP n ↔ μ.card = 2 * n ∧ Graphical μ := by
  simp [GP, mem_Parts]

/-! ### Adding a disjoint edge -/

/-- `d ∪ {1, 1}`. -/
def addTwo (d : YoungDiagram) : YoungDiagram := op d 0 0 2

theorem legal0 (d : YoungDiagram) : d.rowLen (0 + 1) + 0 ≤ d.rowLen 0 := by
  have := d.rowLen_anti 0 1 (by omega); simpa using this

theorem legal0' (d : YoungDiagram) : 0 < d.colLen 0 → 0 < d.rowLen 0 := by
  have := row_col d 0 0; omega

theorem addTwo_col (d : YoungDiagram) : (addTwo d).colLen 0 = d.colLen 0 + 2 :=
  colLen_zero_op d 0 0 2 (legal0 d) (legal0' d)

theorem addTwo_card (d : YoungDiagram) : (addTwo d).card = d.card + 2 := by
  have := card_op d 0 0 2 (legal0 d) (legal0' d) (Or.inr rfl)
  simpa [addTwo] using this

theorem addTwo_row (d : YoungDiagram) (i : ℕ) : (addTwo d).rowLen i =
    if i < d.colLen 0 then d.rowLen i else if i < d.colLen 0 + 2 then 1 else 0 := by
  rw [addTwo, rowLen_op d 0 0 2 (legal0 d) (legal0' d)]
  unfold opRow
  split_ifs <;> simp

theorem addTwo_inj : Function.Injective addTwo := by
  intro d e h
  have hL : d.colLen 0 = e.colLen 0 := by
    have h1 := addTwo_col d
    rw [h, addTwo_col e] at h1
    omega
  refine ext_row fun i => ?_
  have h1 := addTwo_row d i
  rw [h, addTwo_row e i] at h1
  have z1 := row_zero_iff d i
  have z2 := row_zero_iff e i
  split_ifs at h1 <;> omega

/-- A realization of `d` and a disjoint edge give a disconnected realization of `d ∪ {1, 1}`. -/
theorem addTwo_realize (d : YoungDiagram) (hd : 0 < d.colLen 0) (hg : Graphical d) :
    ∃ G, Realizes (addTwo d) G ∧ ¬ G.Connected := by
  obtain ⟨G, hG⟩ := hg
  let H : SimpleGraph (Fin (d.colLen 0) ⊕ Fin 2) := G ⊕g (⊤ : SimpleGraph (Fin 2))
  let e : Fin (d.colLen 0) ⊕ Fin 2 ≃ Fin ((addTwo d).colLen 0) :=
    finSumFinEquiv.trans (finCongr (addTwo_col d).symm)
  have hiso : H ≃g H.map e.toEmbedding := SimpleGraph.Iso.map e H
  have hdeg : ∀ v, ((H.map e.toEmbedding).neighborSet (e v)).ncard = (H.neighborSet v).ncard := by
    intro v
    have : (H.map e.toEmbedding).neighborSet (e v) = e '' H.neighborSet v := by
      ext w
      obtain ⟨w, rfl⟩ := e.surjective w
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image, EmbeddingLike.apply_eq_iff_eq,
        exists_eq_right]
      exact SimpleGraph.map_adj_apply (f := e.toEmbedding)
    rw [this, Set.ncard_image_of_injective _ e.injective]
  refine ⟨H.map e.toEmbedding, ?_, ?_⟩
  · intro v
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [hdeg, addTwo_row]
    rcases v with v | v
    · have hv : ((e (Sum.inl v) : Fin _) : ℕ) = v := by simp [e]
      rw [hv, if_pos v.2, SimpleGraph.neighborSet_sum_inl,
        Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hG v
    · have hv : ((e (Sum.inr v) : Fin _) : ℕ) = d.colLen 0 + v := by simp [e]
      have := v.2
      rw [hv, if_neg (by omega), if_pos (by omega), SimpleGraph.neighborSet_sum_inr,
        Set.ncard_image_of_injective _ Sum.inr_injective]
      have : (⊤ : SimpleGraph (Fin 2)).neighborSet v = {v}ᶜ := by
        ext w; simp [eq_comm]
      rw [this, Set.ncard_compl]
      simp
  · intro hc
    have : Nonempty (Fin (d.colLen 0)) := ⟨⟨0, hd⟩⟩
    exact SimpleGraph.not_connected_sum (G := G) (H := (⊤ : SimpleGraph (Fin 2)))
      (hiso.connected_iff.2 hc)

theorem colLen_pos_of_card {d : YoungDiagram} (h : 0 < d.card) : 0 < d.colLen 0 := by
  by_contra hc
  have := card_eq_sum d 0 (by omega)
  rw [sum_range_zero] at this
  omega

theorem addTwo_mem {n : ℕ} (hn : 2 ≤ n) {d : YoungDiagram} (hd : d ∈ GP (n - 1)) :
    addTwo d ∈ GP n ∧ ¬ ForciblyConnected (addTwo d) := by
  obtain ⟨h1, h2⟩ := mem_GP.1 hd
  obtain ⟨G, hG, hc⟩ := addTwo_realize d (colLen_pos_of_card (by omega)) h2
  exact ⟨mem_GP.2 ⟨by rw [addTwo_card]; omega, G, hG⟩, fun h => hc (h G hG)⟩

open Classical in
/-- First inequality of Theorem 1, with no hypothesis at all: `F(n) ≤ A(n) - A(n-1)`. -/
theorem F_add_le (n : ℕ) (hn : 2 ≤ n) : F n + A (n - 1) ≤ A n := by
  have h1 : ((GP (n - 1)).image addTwo).card = A (n - 1) := card_image_of_injective _ addTwo_inj
  rw [← h1, F, A, ← card_union_of_disjoint]
  · refine card_le_card (union_subset (filter_subset _ _) ?_)
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
    exact (addTwo_mem hn hd).1
  · refine disjoint_left.2 fun x hx hy => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hy
    exact (addTwo_mem hn hd).2 (mem_filter.1 hx).2

/-! ### Critical partitions -/

open Classical in
/-- Graphical partitions of `2n` that are not `d ∪ {1,1}` with `d` graphical. -/
noncomputable def Crit (n : ℕ) : Finset YoungDiagram := GP n \ (GP (n - 1)).image addTwo

open Classical in
theorem card_Crit (n : ℕ) (hn : 2 ≤ n) : (Crit n).card + A (n - 1) = A n := by
  have h1 : ((GP (n - 1)).image addTwo).card = A (n - 1) := card_image_of_injective _ addTwo_inj
  rw [← h1, Crit, A]
  refine card_sdiff_add_card_eq_card ?_
  intro x hx
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
  exact (addTwo_mem hn hd).1

/-- Rows after deleting two parts equal to 1. -/
def delRow (μ : YoungDiagram) (i : ℕ) : ℕ := if i + 2 < μ.colLen 0 then μ.rowLen i else 0

theorem delRow_anti (μ : YoungDiagram) : Antitone (delRow μ) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have := μ.rowLen_anti i (i + 1) (by omega)
  unfold delRow
  split_ifs <;> omega

theorem crit_type (NW : NashWilliams) {n : ℕ} (hn : 2 ≤ n) {l : YoungDiagram} (hl : l ∈ Crit n)
    (hD : (1, 1) ∈ l) : TypeI l ∨ TypeII l := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hI, hII⟩ := hcon
  unfold TypeI at hI
  have hII' : ∀ i, (i, i) ∈ l → 2 ≤ slack l i := by
    intro i hi
    by_contra h
    exact hII ⟨i, hi, by omega⟩
  obtain ⟨hlG, hlc⟩ := mem_sdiff.1 hl
  obtain ⟨hcard, hgr⟩ := mem_GP.1 hlG
  set d := ofRows (delRow l) (delRow_anti l) (l.colLen 0) with hd
  have hrow : ∀ i, d.rowLen i = delRow l i := by
    refine rowLen_ofRows _ _ _ fun i hi => ?_
    unfold delRow
    split_ifs <;> omega
  have h11 := YoungDiagram.mem_iff_lt_colLen.1 hD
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
    refine (NW d ⟨n - 1, by omega⟩).2 fun i hi => ?_
    have := hII' i (hmem i hi)
    rw [hslack i hi]
    omega
  exact hlc (mem_image.2 ⟨d, mem_GP.2 ⟨by omega, hdg⟩, hadd⟩)

/-! ### Corollary 3 -/

/-- `W_J`: half gaps of the first `J` rows. -/
def W (J : ℕ) (l : YoungDiagram) : ℕ := ∑ j ∈ range J, (l.rowLen j - l.rowLen (j + 1)) / 2

open Classical in
theorem weight_one (NW : NashWilliams) (n j : ℕ) (T : YoungDiagram → Prop)
    (S : Finset YoungDiagram) (hS : ∀ l ∈ S, l ∈ GP n ∧ (j + 1, j + 1) ∈ l ∧ T l)
    (huniq : ∀ l ∈ S, ∀ l' ∈ S, ∀ t t' : ℕ, l.rowLen (j + 1) + 2 * t ≤ l.rowLen j →
      l'.rowLen (j + 1) + 2 * t' ≤ l'.rowLen j →
      op l j (2 * t) (2 * t) = op l' j (2 * t') (2 * t') → t = t') :
    ∑ l ∈ S, (l.rowLen j - l.rowLen (j + 1)) / 2 ≤ A n := by
  have h1 : ∑ l ∈ S, (l.rowLen j - l.rowLen (j + 1)) / 2
      = (S.sigma fun l => Finset.Icc 1 ((l.rowLen j - l.rowLen (j + 1)) / 2)).card := by
    rw [card_sigma]; simp
  rw [h1, A]
  have ok : ∀ l : YoungDiagram, ∀ t ∈ Finset.Icc 1 ((l.rowLen j - l.rowLen (j + 1)) / 2),
      l.rowLen (j + 1) + 2 * t ≤ l.rowLen j := by
    intro l t ht
    have := mem_Icc.1 ht
    have := l.rowLen_anti j (j + 1) (by omega)
    omega
  refine card_le_card_of_injOn (fun p => op p.1 j (2 * p.2) (2 * p.2)) ?_ ?_
  · rintro ⟨l, t⟩ hp
    obtain ⟨hl, ht⟩ := mem_sigma.1 hp
    obtain ⟨hG, hj, _⟩ := hS l hl
    obtain ⟨hc, hg⟩ := mem_GP.1 hG
    have := op_graphical NW ⟨n, by omega⟩ hg hj (ok l t ht)
    exact mem_GP.2 ⟨this.2.trans hc, this.1⟩
  · rintro ⟨l, t⟩ hp ⟨l', t'⟩ hp' heq
    obtain ⟨hl, ht⟩ := mem_sigma.1 (mem_coe.1 hp)
    obtain ⟨hl', ht'⟩ := mem_sigma.1 (mem_coe.1 hp')
    have e : t = t' := huniq l hl l' hl' t t' (ok l t ht) (ok l' t' ht') heq
    subst e
    have : l = l' := op_inj (hS l hl).2.1 (hS l' hl').2.1 (ok l t ht) (ok l' t ht') heq
    subst this
    rfl

open Classical in
/-- Corollary 3: the weights of the critical partitions with Durfee side above `J` add up to at most `2 J A(n)`. -/
theorem weight_le (NW : NashWilliams) (n J : ℕ) (hn : 2 ≤ n) :
    ∑ l ∈ (Crit n).filter (fun l => (J, J) ∈ l), W J l ≤ 2 * J * A n := by
  unfold W
  rw [sum_comm]
  have hj : ∀ j ∈ range J, ∑ l ∈ (Crit n).filter (fun l => (J, J) ∈ l),
      (l.rowLen j - l.rowLen (j + 1)) / 2 ≤ 2 * A n := by
    intro j hj
    have hjJ := mem_range.1 hj
    set C := (Crit n).filter (fun l => (J, J) ∈ l) with hC
    have base : ∀ l ∈ C, l ∈ GP n ∧ (j + 1, j + 1) ∈ l ∧ (TypeI l ∨ TypeII l) := by
      intro l hl
      obtain ⟨h1, h2⟩ := mem_filter.1 hl
      exact ⟨(mem_sdiff.1 h1).1, diag_mono h2 hjJ,
        crit_type NW hn h1 (diag_mono h2 (by omega))⟩
    have nonneg : ∀ l ∈ C, ∀ i, (i, i) ∈ l → 0 ≤ slack l i := by
      intro l hl
      obtain ⟨hc, hg⟩ := mem_GP.1 (base l hl).1
      exact (NW l ⟨n, by omega⟩).1 hg
    rw [← sum_filter_add_sum_filter_not C TypeI]
    have p1 : ∑ l ∈ C.filter TypeI, (l.rowLen j - l.rowLen (j + 1)) / 2 ≤ A n := by
      refine weight_one NW n j TypeI _ (fun l hl => ?_) ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 hl
        exact ⟨(base l h1).1, (base l h1).2.1, h2⟩
      · intro l hl l' hl' t t' ht ht' h
        obtain ⟨h1, h2⟩ := mem_filter.1 hl
        obtain ⟨h1', h2'⟩ := mem_filter.1 hl'
        exact t_unique_I (base l h1).2.1 (base l' h1').2.1 ht ht' h2 h2' h
    have p2 : ∑ l ∈ C.filter (fun l => ¬ TypeI l), (l.rowLen j - l.rowLen (j + 1)) / 2 ≤ A n := by
      refine weight_one NW n j TypeII _ (fun l hl => ?_) ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 hl
        exact ⟨(base l h1).1, (base l h1).2.1, (base l h1).2.2.resolve_left h2⟩
      · intro l hl l' hl' t t' ht ht' h
        obtain ⟨h1, h2⟩ := mem_filter.1 hl
        obtain ⟨h1', h2'⟩ := mem_filter.1 hl'
        exact le_antisymm
          (t_le_II (base l' h1').2.1 (base l h1).2.1 ht' ht ((base l' h1').2.2.resolve_left h2')
            (nonneg l h1) h.symm)
          (t_le_II (base l h1).2.1 (base l' h1').2.1 ht ht' ((base l h1).2.2.resolve_left h2)
            (nonneg l' h1') h)
    exact (add_le_add p1 p2).trans (by omega)
  calc _ ≤ ∑ _j ∈ range J, 2 * A n := sum_le_sum hj
    _ = 2 * J * A n := by rw [sum_const, card_range, smul_eq_mul]; ring

end Forcibly
