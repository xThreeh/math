import GraphicalPartitionsFormula.SuccessiveRanks

/-!
# The Erdos-Gallai theorem in Nash-Williams form

A complete proof of `NashWilliams`. Necessity is a double count of the edges at the first rows.
For sufficiency, when all the slacks are zero the graph is written down; otherwise a cell can be
moved up so that the slacks stay nonnegative, and a realization of the new partition gives one of
the old partition by moving one end of an edge.
-/

open Finset

namespace GraphicalPartitionsFormula.Diagram

/-- Some simple graph on `M` vertices has degrees `f 0, ..., f (M - 1)`. -/
def Gr (M : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin M), ∀ v, (G.neighborSet v).ncard = f v

/-! ### Moving one end of an edge -/

theorem exists_transfer {V : Type*} [Finite V] (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (h : (G.neighborSet v).ncard < (G.neighborSet u).ncard) :
    ∃ G' : SimpleGraph V, (G'.neighborSet u).ncard + 1 = (G.neighborSet u).ncard ∧
      (G'.neighborSet v).ncard = (G.neighborSet v).ncard + 1 ∧
      ∀ x, x ≠ u → x ≠ v → (G'.neighborSet x).ncard = (G.neighborSet x).ncard := by
  classical
  obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w, G.Adj u w ∧ ¬ G.Adj v w ∧ w ≠ v := by
    by_contra hc
    push Not at hc
    have h1 : G.neighborSet u \ {v} ⊆ G.neighborSet v \ {u} := by
      rintro w ⟨hw, hne⟩
      refine ⟨?_, fun e => G.loopless.irrefl u (by rwa [Set.mem_singleton_iff.1 e] at hw)⟩
      by_contra hn
      exact hne (hc w hw hn)
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    by_cases ha : G.Adj u v
    · have a1 := Set.ncard_sdiff_singleton_add_one (s := G.neighborSet u) (a := v) ha
      have a2 := Set.ncard_sdiff_singleton_add_one (s := G.neighborSet v) (a := u) ha.symm
      omega
    · rw [Set.sdiff_singleton_eq_self (show v ∉ G.neighborSet u from ha),
        Set.sdiff_singleton_eq_self (show u ∉ G.neighborSet v from fun e => ha (SimpleGraph.Adj.symm e))] at h2
      omega
  have hwu : w ≠ u := fun e => G.loopless.irrefl u (e ▸ hw1)
  let G' : SimpleGraph V :=
    { Adj := fun x y => (G.Adj x y ∧ ¬ (x = u ∧ y = w) ∧ ¬ (x = w ∧ y = u)) ∨
        (x = v ∧ y = w) ∨ (x = w ∧ y = v)
      symm := ⟨fun x y hxy => by
        rcases hxy with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨a.symm, fun e => c ⟨e.2, e.1⟩, fun e => b ⟨e.2, e.1⟩⟩
        · exact Or.inr (Or.inr ⟨b, a⟩)
        · exact Or.inr (Or.inl ⟨b, a⟩)⟩
      loopless := ⟨fun x hx => by
        rcases hx with ⟨a, _⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact G.loopless.irrefl x a
        · exact hw3 (b.symm.trans a)
        · exact hw3 (a.symm.trans b)⟩ }
  have hadj : ∀ x y, G'.Adj x y ↔ (G.Adj x y ∧ ¬ (x = u ∧ y = w) ∧ ¬ (x = w ∧ y = u)) ∨
        (x = v ∧ y = w) ∨ (x = w ∧ y = v) := fun _ _ => Iff.rfl
  refine ⟨G', ?_, ?_, ?_⟩
  · have e : G'.neighborSet u = G.neighborSet u \ {w} := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, hadj, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨a, b, _⟩ | ⟨a, _⟩ | ⟨a, _⟩)
        · exact ⟨a, fun e => b ⟨trivial, e⟩⟩
        · exact absurd a huv
        · exact absurd a.symm hwu
      · rintro ⟨a, b⟩
        exact Or.inl ⟨a, fun e => b e.2, fun e => hwu e.1.symm⟩
    rw [e]
    exact Set.ncard_sdiff_singleton_add_one (s := G.neighborSet u) hw1
  · have e : G'.neighborSet v = insert w (G.neighborSet v) := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, hadj, Set.mem_insert_iff]
      constructor
      · rintro (⟨a, _⟩ | ⟨_, b⟩ | ⟨a, _⟩)
        · exact Or.inr a
        · exact Or.inl b
        · exact absurd a.symm hw3
      · rintro (a | a)
        · exact Or.inr (Or.inl ⟨trivial, a⟩)
        · exact Or.inl ⟨a, fun e => huv e.1.symm, fun e => hw3 e.1.symm⟩
    rw [e]
    exact Set.ncard_insert_of_notMem (s := G.neighborSet v) hw2
  · intro x hxu hxv
    by_cases hxw : x = w
    · subst hxw
      have e : G'.neighborSet x = insert v (G.neighborSet x \ {u}) := by
        ext y
        simp only [SimpleGraph.mem_neighborSet, hadj, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff]
        constructor
        · rintro (⟨a, _, c⟩ | ⟨a, _⟩ | ⟨_, b⟩)
          · exact Or.inr ⟨a, fun e => c ⟨trivial, e⟩⟩
          · exact absurd a hxv
          · exact Or.inl b
        · rintro (a | ⟨a, b⟩)
          · exact Or.inr (Or.inr ⟨trivial, a⟩)
          · exact Or.inl ⟨a, fun e => hxu e.1, fun e => b e.2⟩
      rw [e, Set.ncard_insert_of_notMem (s := G.neighborSet x \ {u}) (fun h => hw2 (SimpleGraph.Adj.symm h.1))]
      exact Set.ncard_sdiff_singleton_add_one (s := G.neighborSet x) hw1.symm
    · congr 1
      ext y
      simp only [SimpleGraph.mem_neighborSet, hadj]
      constructor
      · rintro (⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩)
        · exact a
        · exact absurd a hxv
        · exact absurd a hxw
      · exact fun a => Or.inl ⟨a, fun e => hxu e.1, fun e => hxw e.1⟩

/-! ### Moving a cell up -/

variable {μ : YoungDiagram}

/-- Take the last cell of row `r` (in column `c`) and put it at the end of row `a < r` (in column `b`). -/
structure Movable (μ : YoungDiagram) (r c a b : ℕ) : Prop where
  row_r : μ.rowLen r = c + 1
  col_c : μ.colLen c = r + 1
  row_a : μ.rowLen a = b
  col_b : μ.colLen b = a
  lt : a < r

/-- The diagram after the move. -/
def moveUp (μ : YoungDiagram) (r c a b : ℕ) (h : Movable μ r c a b) : YoungDiagram where
  cells := insert (a, b) (μ.cells.erase (r, c))
  isLowerSet := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    rintro ⟨x, y⟩ ⟨x', y'⟩ hle hm
    have e1 : x' ≤ x := hle.1
    have e2 : y' ≤ y := hle.2
    simp only [coe_insert, coe_erase, Set.mem_insert_iff, Set.mem_sdiff, mem_coe,
      YoungDiagram.mem_cells, Set.mem_singleton_iff, Prod.mk.injEq] at hm ⊢
    have a1 := mem_row μ x y
    have a2 := mem_col μ x y
    have b1 := mem_row μ x' y'
    have b2 := mem_col μ x' y'
    have c1 := μ.rowLen_anti x' x e1
    have c2 := μ.colLen_anti y' y e2
    by_cases hx : x' = a
    · subst hx
      by_cases hy : y' = b
      · exact Or.inl ⟨rfl, hy⟩
      · right
        refine ⟨?_, by omega⟩
        rw [b1]
        rcases hm with hm | ⟨hm, _⟩
        · omega
        · have := a1.1 hm; omega
    · right
      rcases hm with ⟨rfl, rfl⟩ | ⟨hm, hn⟩
      · exact ⟨b2.2 (by omega), by omega⟩
      · refine ⟨μ.up_left_mem e1 e2 hm, ?_⟩
        rintro ⟨rfl, rfl⟩
        have p1 := (mem_row μ x' y).1 (μ.up_left_mem e1 le_rfl hm)
        have p2 := (mem_col μ x y').1 (μ.up_left_mem le_rfl e2 hm)
        exact hn ⟨by omega, by omega⟩

section
variable {r c a b : ℕ} (h : Movable μ r c a b)
include h

theorem mem_moveUp (x y : ℕ) :
    (x, y) ∈ moveUp μ r c a b h ↔ (x = a ∧ y = b) ∨ ((x, y) ∈ μ ∧ ¬ (x = r ∧ y = c)) := by
  rw [← YoungDiagram.mem_cells]
  simp only [moveUp, mem_insert, mem_erase, YoungDiagram.mem_cells, ne_eq, Prod.mk.injEq]
  tauto

theorem c_lt_b : c < b := by
  have := μ.rowLen_anti a r h.lt.le
  have := h.row_r
  have := h.row_a
  have h1 := h.col_c
  have h2 := h.col_b
  omega

theorem rowLen_moveUp (x : ℕ) : ((moveUp μ r c a b h).rowLen x : ℤ) =
    μ.rowLen x - (if x = r then 1 else 0) + (if x = a then 1 else 0) := by
  have h1 := h.row_r
  have h3 := h.row_a
  have h5 := h.lt
  have key : (moveUp μ r c a b h).rowLen x =
      if x = r then c else if x = a then b + 1 else μ.rowLen x := by
    refine eq_of_lt_iff fun y => ?_
    rw [← mem_row, mem_moveUp, mem_row]
    split_ifs with e1 e2
    · subst e1; omega
    · subst e2; omega
    · omega
  rw [key]
  split_ifs with e1 e2 e2
  · omega
  · subst e1; omega
  · subst e2; omega
  · omega

theorem colLen_moveUp (y : ℕ) : ((moveUp μ r c a b h).colLen y : ℤ) =
    μ.colLen y - (if y = c then 1 else 0) + (if y = b then 1 else 0) := by
  have h1 := h.col_c
  have h3 := h.col_b
  have h5 := c_lt_b h
  have key : (moveUp μ r c a b h).colLen y =
      if y = c then r else if y = b then a + 1 else μ.colLen y := by
    refine eq_of_lt_iff fun x => ?_
    rw [← mem_col, mem_moveUp, mem_col]
    split_ifs with e1 e2
    · subst e1; omega
    · subst e2; omega
    · omega
  rw [key]
  split_ifs with e1 e2 e2
  · omega
  · subst e1; omega
  · subst e2; omega
  · omega

theorem slack_moveUp (i : ℕ) : slack (moveUp μ r c a b h) i = slack μ i
    - (if c ≤ i then 1 else 0) + (if b ≤ i then 1 else 0)
    + (if r ≤ i then 1 else 0) - (if a ≤ i then 1 else 0) := by
  have ind : ∀ z : ℕ, ∑ k ∈ range (i + 1), (if k = z then (1 : ℤ) else 0) = if z ≤ i then 1 else 0 := by
    intro z
    rw [sum_ite_eq']
    simp
  unfold slack
  simp only [rowLen_moveUp h, colLen_moveUp h]
  rw [← ind c, ← ind b, ← ind r, ← ind a, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem notMem_new : (a, b) ∉ μ.cells.erase (r, c) := by
  rw [mem_erase, YoungDiagram.mem_cells, mem_row]
  have := h.row_a
  omega

theorem mem_old : (r, c) ∈ μ.cells := by
  rw [YoungDiagram.mem_cells, mem_row]
  have := h.row_r
  omega

theorem card_moveUp : (moveUp μ r c a b h).card = μ.card := by
  have e : (moveUp μ r c a b h).card = (insert (a, b) (μ.cells.erase (r, c))).card := rfl
  rw [e, card_insert_of_notMem (notMem_new h), card_erase_add_one (mem_old h)]

theorem height_moveUp : ∑ z ∈ (moveUp μ r c a b h).cells, z.1 < ∑ z ∈ μ.cells, z.1 := by
  have e : (moveUp μ r c a b h).cells = insert (a, b) (μ.cells.erase (r, c)) := rfl
  rw [e, sum_insert (notMem_new h), ← add_sum_erase _ _ (mem_old h)]
  have := h.lt
  simp only
  omega

theorem gr_of_moveUp {M : ℕ} (hM : μ.colLen 0 ≤ M) (hg : Gr M (moveUp μ r c a b h).rowLen) :
    Gr M μ.rowLen := by
  obtain ⟨G, hG⟩ := hg
  have h5 := h.lt
  have h2 := h.col_c
  have h6 := μ.colLen_anti 0 c (Nat.zero_le _)
  have ea := rowLen_moveUp h a
  have er := rowLen_moveUp h r
  rw [if_neg (by omega), if_pos rfl] at ea
  rw [if_pos rfl, if_neg (by omega)] at er
  have han := μ.rowLen_anti a r h5.le
  let u : Fin M := ⟨a, by omega⟩
  let v : Fin M := ⟨r, by omega⟩
  have huv : u ≠ v := fun e => by have := congrArg Fin.val e; simp only [u, v] at this; omega
  have e1 : (G.neighborSet u).ncard = (moveUp μ r c a b h).rowLen a := hG u
  have e2 : (G.neighborSet v).ncard = (moveUp μ r c a b h).rowLen r := hG v
  obtain ⟨G', g1, g2, g3⟩ := exists_transfer G huv (by omega)
  refine ⟨G', fun x => ?_⟩
  by_cases hx : x = u
  · subst hx; simp only [u] at *; omega
  · by_cases hx' : x = v
    · subst hx'; simp only [v] at *; omega
    · rw [g3 x hx hx', hG x]
      have := rowLen_moveUp h x
      rw [if_neg (fun e => hx' (Fin.ext e)), if_neg (fun e => hx (Fin.ext e))] at this
      omega

end

/-! ### The Durfee square -/

theorem exists_durfee (μ : YoungDiagram) : ∃ d, ∀ i, i < d ↔ (i, i) ∈ μ := by
  classical
  have h : ∃ d, (d, d) ∉ μ := by
    refine ⟨μ.colLen 0, fun hc => ?_⟩
    have := (mem_col μ _ _).1 hc
    have := μ.colLen_anti 0 (μ.colLen 0) (Nat.zero_le _)
    omega
  refine ⟨Nat.find h, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · by_contra hc; exact Nat.find_min h hi hc
  · by_contra hc
    exact Nat.find_spec h (μ.up_left_mem (by omega) (by omega) hi)

theorem slack_zero (μ : YoungDiagram) : slack μ 0 = μ.colLen 0 - μ.rowLen 0 - 1 := by
  simp [slack]

theorem slack_succ (μ : YoungDiagram) (i : ℕ) :
    slack μ (i + 1) = slack μ i + (μ.colLen (i + 1) - μ.rowLen (i + 1) - 1) := by
  unfold slack
  rw [sum_range_succ]

section
variable {d : ℕ} (hd : ∀ i, i < d ↔ (i, i) ∈ μ)
include hd

theorem row_ge {i : ℕ} (hi : i < d) : d ≤ μ.rowLen i := by
  have := (mem_row μ i (d - 1)).1 (μ.up_left_mem (by omega) le_rfl ((hd (d - 1)).1 (by omega)))
  omega

theorem col_ge {i : ℕ} (hi : i < d) : d ≤ μ.colLen i := by
  have := (mem_col μ (d - 1) i).1 (μ.up_left_mem le_rfl (by omega) ((hd (d - 1)).1 (by omega)))
  omega

theorem row_le {i : ℕ} (hi : d ≤ i) : μ.rowLen i ≤ i := by
  by_contra hc
  have := (hd i).2 ((mem_row μ i i).2 (by omega))
  omega

theorem col_le {i : ℕ} (hi : d ≤ i) : μ.colLen i ≤ i := by
  by_contra hc
  have := (hd i).2 ((mem_col μ i i).2 (by omega))
  omega

theorem card_durfee : μ.card + d * d = ∑ k ∈ range d, μ.rowLen k + ∑ k ∈ range d, μ.colLen k := by
  classical
  have h1 : ∑ k ∈ range d, μ.rowLen k = (μ.cells.filter fun c => c.1 < d).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range d)
      (fun c hc => mem_coe.2 (mem_range.2 (mem_filter.1 hc).2))]
    refine sum_congr rfl fun k hk => ?_
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, filter_filter]
    congr 1
    refine filter_congr fun c _ => ⟨fun e => ⟨by rw [e]; exact mem_range.1 hk, e⟩, fun e => e.2⟩
  have h2 : ∑ k ∈ range d, μ.colLen k = (μ.cells.filter fun c => c.2 < d).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := range d)
      (fun c hc => mem_coe.2 (mem_range.2 (mem_filter.1 hc).2))]
    refine sum_congr rfl fun k hk => ?_
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, filter_filter]
    congr 1
    refine filter_congr fun c _ => ⟨fun e => ⟨by rw [e]; exact mem_range.1 hk, e⟩, fun e => e.2⟩
  have h3 : (μ.cells.filter fun c => c.1 < d) ∪ (μ.cells.filter fun c => c.2 < d) = μ.cells := by
    ext ⟨x, y⟩
    simp only [mem_union, mem_filter, YoungDiagram.mem_cells]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases hx : x < d
      · exact Or.inl ⟨h, hx⟩
      · refine Or.inr ⟨h, ?_⟩
        by_contra hy
        have := (hd d).2 (μ.up_left_mem (by omega) (by omega) h)
        omega
  have h4 : (μ.cells.filter fun c => c.1 < d) ∩ (μ.cells.filter fun c => c.2 < d) =
      range d ×ˢ range d := by
    ext ⟨x, y⟩
    simp only [mem_inter, mem_filter, YoungDiagram.mem_cells, mem_product, mem_range]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h.2, h'.2⟩
    · rintro ⟨h, h'⟩
      have : (x, y) ∈ μ := (mem_row μ x y).2 (by have := row_ge hd h; omega)
      exact ⟨⟨this, h⟩, this, h'⟩
  have h5 := card_union_add_card_inter (μ.cells.filter fun c => c.1 < d)
    (μ.cells.filter fun c => c.2 < d)
  rw [h3, h4, card_product, card_range] at h5
  rw [h1, h2]
  exact h5

theorem even_last (he : Even μ.card) (h0 : 0 < d) : Even (slack μ (d - 1)) := by
  have h1 := card_durfee hd
  have h2 : slack μ (d - 1) = (∑ k ∈ range d, μ.colLen k : ℕ) - (∑ k ∈ range d, μ.rowLen k : ℕ) - d := by
    unfold slack
    rw [Nat.sub_add_cancel h0, sum_sub_distrib, sum_sub_distrib]
    push_cast
    simp
  obtain ⟨m, hm⟩ := he
  obtain ⟨q, hq⟩ := Nat.even_mul_succ_self d
  have h3 : d * d + d = q + q := by rw [← hq]; ring
  rw [Int.even_iff, h2]
  omega

/-! ### All slacks zero -/

theorem gr_base {M : ℕ} (hM : μ.colLen 0 ≤ M) (h0 : ∀ i < d, μ.colLen i = μ.rowLen i + 1) :
    Gr M μ.rowLen := by
  classical
  let G : SimpleGraph (Fin M) :=
    { Adj := fun x y => ((x : ℕ) < y ∧ ((y : ℕ), (x : ℕ)) ∈ μ) ∨ ((y : ℕ) < x ∧ ((x : ℕ), (y : ℕ)) ∈ μ)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by rcases h with h | h <;> exact lt_irrefl _ h.1⟩ }
  refine ⟨G, fun v => ?_⟩
  have hv := μ.colLen_anti 0 v (Nat.zero_le _)
  have e : Fin.val '' (G.neighborSet v) =
      ((range (min v (μ.rowLen v)) ∪ Ioo (v : ℕ) (μ.colLen v) : Finset ℕ) : Set ℕ) := by
    ext y
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, coe_union, Set.mem_union, mem_coe,
      mem_range, mem_Ioo]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hw with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨a, (mem_col _ _ _).1 b⟩
      · exact Or.inl (lt_min a ((mem_row _ _ _).1 b))
    · rintro (a | ⟨a, b⟩)
      · refine ⟨⟨y, by omega⟩, Or.inr ⟨by simp only; omega, (mem_row _ _ _).2 (by simp only; omega)⟩, rfl⟩
      · exact ⟨⟨y, by omega⟩, Or.inl ⟨a, (mem_col _ _ _).2 b⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ Fin.val_injective, e, Set.ncard_coe_finset,
    card_union_of_disjoint, card_range, Nat.card_Ioo]
  · by_cases hvd : (v : ℕ) < d
    · have := h0 v hvd
      have := row_ge hd hvd
      omega
    · have := row_le hd (not_lt.1 hvd)
      have := col_le hd (not_lt.1 hvd)
      omega
  · refine disjoint_left.2 fun y h1 h2 => ?_
    have := mem_range.1 h1
    have := (mem_Ioo.1 h2).1
    omega

/-! ### Some slack positive -/

theorem exists_move (he : Even μ.card) (hs : ∀ i < d, 0 ≤ slack μ i)
    (hp : ∃ i, i < d ∧ 0 < slack μ i) :
    ∃ r c a b, ∃ h : Movable μ r c a b,
      ∀ i, (i, i) ∈ moveUp μ r c a b h → 0 ≤ slack (moveUp μ r c a b h) i := by
  classical
  obtain ⟨i₀, ⟨hi, hpos⟩, hmin⟩ : ∃ i₀, (i₀ < d ∧ 0 < slack μ i₀) ∧ ∀ i < i₀, slack μ i = 0 := by
    refine ⟨Nat.find hp, Nat.find_spec hp, fun i hi => ?_⟩
    have h1 := Nat.find_min hp hi
    have h2 := (Nat.find_spec hp).1
    have h3 := hs i (by omega)
    by_contra hc
    exact h1 ⟨by omega, by omega⟩
  -- the row `i₀` can receive a cell
  have hbig : μ.rowLen i₀ + 2 ≤ μ.colLen i₀ := by
    cases i₀ with
    | zero => rw [slack_zero] at hpos; omega
    | succ j => rw [slack_succ, hmin j (by omega)] at hpos; omega
  have hrow : ∀ j, j + 1 = i₀ → μ.rowLen i₀ < μ.rowLen j := by
    intro j hj
    have h1 := μ.colLen_anti j i₀ (by omega)
    have h2 : μ.colLen j = μ.rowLen j + 1 := by
      cases j with
      | zero => have := hmin 0 (by omega); rw [slack_zero] at this; omega
      | succ m =>
        have := hmin (m + 1) (by omega)
        rw [slack_succ, hmin m (by omega)] at this
        omega
    omega
  have hr0 := row_ge hd hi
  by_cases hz : ∃ z, z < d ∧ i₀ < z ∧ slack μ z = 0
  · -- a zero slack after `i₀`
    obtain ⟨z, ⟨hzd, hiz, hz0⟩, hzmin⟩ : ∃ z, (z < d ∧ i₀ < z ∧ slack μ z = 0) ∧
        ∀ i, i₀ ≤ i → i < z → 0 < slack μ i := by
      refine ⟨Nat.find hz, Nat.find_spec hz, fun i h1 h2 => ?_⟩
      have h3 := Nat.find_min hz h2
      have h4 := (Nat.find_spec hz).1
      have h5 := hs i (by omega)
      by_contra hc
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact hc hpos
      · exact h3 ⟨by omega, h1, by omega⟩
    have hcz : μ.colLen z ≤ μ.rowLen z := by
      obtain ⟨j, rfl⟩ : ∃ j, z = j + 1 := ⟨z - 1, by omega⟩
      have := hzmin j (by omega) (by omega)
      rw [slack_succ] at hz0
      omega
    have hrz := μ.rowLen_anti i₀ z hiz.le
    have hzc := col_ge hd hzd
    -- row `r` is the last one of column `i₀`
    obtain ⟨r, hr⟩ : ∃ r, μ.colLen i₀ = r + 1 := ⟨μ.colLen i₀ - 1, by omega⟩
    have m1 := (mem_row μ r i₀).1 ((mem_col μ r i₀).2 (by omega))
    obtain ⟨c, hc⟩ : ∃ c, μ.rowLen r = c + 1 := ⟨μ.rowLen r - 1, by omega⟩
    obtain ⟨s, hs'⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have k1 : ∀ x y, y < μ.rowLen x ↔ x < μ.colLen y := row_col μ
    have hcr : μ.colLen c = r + 1 := by
      have a1 := (k1 r c).1 (by omega)
      have a2 := μ.colLen_anti i₀ c (by omega)
      omega
    have hbz : μ.rowLen s ≤ z := by
      by_contra hcon
      have := (k1 s z).1 (by omega)
      omega
    have hcb : c < μ.rowLen s := by have := μ.rowLen_anti s r (by omega); omega
    have hba : μ.colLen (μ.rowLen s) ≤ s := by
      by_contra hcon
      have := (k1 s (μ.rowLen s)).2 (by omega)
      omega
    have had : d ≤ μ.colLen (μ.rowLen s) := hzc.trans (μ.colLen_anti _ _ hbz)
    have hrow_a : μ.rowLen (μ.colLen (μ.rowLen s)) = μ.rowLen s := by
      have a1 := μ.rowLen_anti (μ.colLen (μ.rowLen s)) s hba
      by_contra hcon
      have := (k1 (μ.colLen (μ.rowLen s)) (μ.rowLen s)).1 (by omega)
      omega
    have h : Movable μ r c (μ.colLen (μ.rowLen s)) (μ.rowLen s) :=
      ⟨hc, hcr, hrow_a, rfl, by omega⟩
    refine ⟨r, c, _, _, h, fun i hi' => ?_⟩
    have hid : i < d := by
      rw [mem_moveUp] at hi'
      rcases hi' with ⟨h1, h2⟩ | ⟨h1, _⟩
      · omega
      · exact (hd i).2 h1
    rw [slack_moveUp h]
    have a1 := hs i hid
    have a2 : i₀ ≤ i → i < z → 0 < slack μ i := hzmin i
    split_ifs <;> omega
  · -- all slacks positive from `i₀` on
    have hall : ∀ i, i₀ ≤ i → i < d → 0 < slack μ i := by
      intro i h1 h2
      have h5 := hs i h2
      by_contra hc
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact hc hpos
      · exact hz ⟨i, h2, h1, by omega⟩
    have hlast : 2 ≤ slack μ (d - 1) := by
      have h1 := hall (d - 1) (by omega) (by omega)
      obtain ⟨m, hm⟩ := even_last hd he (by omega)
      omega
    let P : ℕ → Prop := fun c => d + 1 ≤ μ.colLen c
    have hP : P i₀ := by simp only [P]; omega
    let c := Nat.findGreatest P (d - 1)
    have c1 : P c := Nat.findGreatest_spec (P := P) (by omega : i₀ ≤ d - 1) hP
    have c2 : i₀ ≤ c := Nat.le_findGreatest (by omega) hP
    have c3 : c ≤ d - 1 := Nat.findGreatest_le _
    have c4 : ∀ x, c < x → x < d → μ.colLen x ≤ d := by
      intro x h1 h2
      have := Nat.findGreatest_is_greatest (P := P) (n := d - 1) (k := x) h1 (by omega)
      simp only [P] at this
      omega
    simp only [P] at c1
    clear_value c
    have c5 : μ.colLen (c + 1) ≤ d := by
      by_cases h1 : c + 1 < d
      · exact c4 _ (by omega) h1
      · have := col_le hd (i := c + 1) (by omega); omega
    have hdown : ∀ j i, c ≤ i → i + j < d → slack μ (i + j) ≤ slack μ i := by
      intro j
      induction j with
      | zero => intro i _ _; exact le_rfl
      | succ j ih =>
        intro i h1 h2
        have h3 := ih i h1 (by omega)
        have h4 := c4 (i + j + 1) (by omega) h2
        have h5 := row_ge hd (i := i + j + 1) h2
        rw [← Nat.add_assoc, slack_succ]
        omega
    have k1 : ∀ x y, y < μ.rowLen x ↔ x < μ.colLen y := row_col μ
    obtain ⟨r, hr⟩ : ∃ r, μ.colLen c = r + 1 := ⟨μ.colLen c - 1, by omega⟩
    have hrc : μ.rowLen r = c + 1 := by
      have a1 := (k1 r c).2 (by omega)
      by_contra hcon
      have := (k1 r (c + 1)).1 (by omega)
      omega
    have hcol : μ.colLen (μ.rowLen i₀) = i₀ := by
      have a1 : ¬ i₀ < μ.colLen (μ.rowLen i₀) := fun e => by
        have := (k1 i₀ (μ.rowLen i₀)).2 e; omega
      by_contra hcon
      have := (k1 (i₀ - 1) (μ.rowLen i₀)).1 (hrow (i₀ - 1) (by omega))
      omega
    have h : Movable μ r c i₀ (μ.rowLen i₀) := ⟨hrc, hr, rfl, hcol, by omega⟩
    refine ⟨r, c, _, _, h, fun i hi' => ?_⟩
    have hid : i < d := by
      rw [mem_moveUp] at hi'
      rcases hi' with ⟨h1, h2⟩ | ⟨h1, _⟩
      · omega
      · exact (hd i).2 h1
    rw [slack_moveUp h]
    have a1 := hs i hid
    have a2 : i₀ ≤ i → 0 < slack μ i := fun e => hall i e hid
    have a3 : c ≤ i → 2 ≤ slack μ i := fun e => by
      have := hdown (d - 1 - i) i e (by omega)
      rw [show i + (d - 1 - i) = d - 1 by omega] at this
      omega
    split_ifs <;> omega

end

theorem gr_of_slack (m : ℕ) : ∀ μ : YoungDiagram, ∑ z ∈ μ.cells, z.1 = m → ∀ M, μ.colLen 0 ≤ M →
    Even μ.card → (∀ i, (i, i) ∈ μ → 0 ≤ slack μ i) → Gr M μ.rowLen := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro μ hm M hM he hs
    obtain ⟨d, hd⟩ := exists_durfee μ
    have hs' : ∀ i < d, 0 ≤ slack μ i := fun i hi => hs i ((hd i).1 hi)
    by_cases hp : ∃ i, i < d ∧ 0 < slack μ i
    · obtain ⟨r, c, a, b, h, hn⟩ := exists_move hd he hs' hp
      refine gr_of_moveUp h hM (ih _ (hm ▸ height_moveUp h) _ rfl M ?_ ?_ hn)
      · have h1 := colLen_moveUp h 0
        have h2 := c_lt_b h
        rw [if_neg (by omega : ¬ 0 = b)] at h1
        split_ifs at h1 <;> omega
      · rw [card_moveUp h]; exact he
    · have h0 : ∀ i < d, slack μ i = 0 := by
        intro i hi
        have := hs' i hi
        by_contra hc
        exact hp ⟨i, hi, by omega⟩
      refine gr_base hd hM fun i hi => ?_
      cases i with
      | zero => have := h0 0 hi; rw [slack_zero] at this; omega
      | succ j =>
        have := h0 (j + 1) hi
        rw [slack_succ, h0 j (by omega)] at this
        omega

/-! ### Necessity -/

theorem slack_of_graphical (hg : Graphical μ) (i : ℕ) (hi : (i, i) ∈ μ) : 0 ≤ slack μ i := by
  classical
  obtain ⟨G, hG⟩ := hg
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
  have hv : ∀ v : Fin (μ.colLen 0), (∑ k ∈ range (i + 1), if g k v then 1 else 0) +
      (if (v : ℕ) < i + 1 then 1 else 0) ≤ ∑ k ∈ range (i + 1), if k < μ.rowLen v then 1 else 0 := by
    intro v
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
      have b4 := (mem_row μ v i).1 (μ.up_left_mem (by omega) le_rfl hi)
      omega
    · have b3 := card_filter_le (range (i + 1)) (fun k => g k v)
      rw [card_range] at b3
      omega
  have h1 := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin (μ.colLen 0)))) => hv v
  rw [sum_add_distrib, sum_comm, ← sum_congr rfl hrow, sum_comm (s := univ), ← sum_congr rfl hcol] at h1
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
  have h3 : ((∑ k ∈ range (i + 1), μ.rowLen k : ℕ) : ℤ) + (i + 1 : ℕ) ≤
      (∑ k ∈ range (i + 1), μ.colLen k : ℕ) := by exact_mod_cast h1
  push_cast at h3 ⊢
  omega

/-- The Erdos-Gallai theorem in the form of Nash-Williams. -/
theorem nashWilliams : NashWilliams := fun μ he =>
  ⟨fun hg => slack_of_graphical hg, fun hs => gr_of_slack _ μ rfl _ le_rfl he hs⟩

/-- Every partition of an even number whose successive ranks are all negative is graphical, and the
others inject into the partitions of `N - 1`: the theorem of Erdos and Richmond. -/
theorem erdosRichmond_card (n : ℕ) : (Parts (2 * n)).card ≤ A n + (Parts (2 * n - 1)).card := by
  classical
  refine (parts_le_good (2 * n)).trans (Nat.add_le_add_right (card_le_card fun l hl => ?_) _)
  obtain ⟨h1, h2⟩ := mem_filter.1 hl
  have h3 := mem_Parts.1 h1
  exact mem_GP.2 ⟨h3, (nashWilliams l (by rw [h3]; exact even_two_mul n)).2 (slack_of_good h2)⟩

end GraphicalPartitionsFormula.Diagram
