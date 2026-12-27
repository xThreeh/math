import Mathlib

/-!
# Critical graphical partitions: the combinatorial half

Partitions are Young diagrams, `rowLen i` is the part with index `i` (from 0) and `colLen k`
the conjugate part. Graphical and forcibly connected are defined with simple graphs.
The Nash-Williams form of the Erdos-Gallai theorem (`NashWilliams`) appears here as a hypothesis.
It is proved in `ErdosGallai`, so the final theorems do not assume it.
-/

open Finset

namespace GraphicalPartitionsFormula.Diagram

/-- `G` has the parts of `μ` as its degrees (no isolated vertices, since rows below `colLen 0` are positive). -/
def Realizes (μ : YoungDiagram) (G : SimpleGraph (Fin (μ.colLen 0))) : Prop :=
  ∀ v, (G.neighborSet v).ncard = μ.rowLen v

/-- `μ` is the degree sequence of a simple graph without isolated vertices. -/
def Graphical (μ : YoungDiagram) : Prop := ∃ G, Realizes μ G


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

theorem diag_mono {μ : YoungDiagram} {i k : ℕ} (h : (i, i) ∈ μ) (hk : k ≤ i) : (k, k) ∈ μ :=
  μ.up_left_mem hk hk h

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

theorem mem_GP {n : ℕ} {μ : YoungDiagram} : μ ∈ GP n ↔ μ.card = 2 * n ∧ Graphical μ := by
  simp [GP, mem_Parts]

/-! ### Adding a disjoint edge -/
end GraphicalPartitionsFormula.Diagram
