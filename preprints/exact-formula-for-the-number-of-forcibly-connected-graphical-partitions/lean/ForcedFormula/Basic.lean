import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Partitions as Young diagrams, and the pair of ones

`rowLen i` is the part with index `i` (from 0) and `colLen k` the conjugate part, so `colLen 0` is the number
of parts and `colLen 0 - colLen 1` the number of parts equal to 1. Graphical and forcibly connected are
defined with simple graphs.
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


end Forcibly
