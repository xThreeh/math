import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The theorem of Cairns and Mendan on degrees of graphs with loops

A graph with at most one loop at each vertex is a symmetric relation, and a loop adds two to the degree.
For sufficiency, when all the slacks are zero the graph is written down. Otherwise a cell of the diagram can be
moved up so that the slacks stay nonnegative, and a realization of the new partition gives one of the old
partition by moving one end of an edge.
-/

open Finset

namespace DegreesWithLoops

section Graphs
variable {V : Type*} [Fintype V]

open Classical in
/-- The degree of `v`. A loop is counted twice. -/
noncomputable def deg (A : V → V → Prop) (v : V) : ℕ :=
  (∑ y, if A v y then 1 else 0) + if A v v then 1 else 0

/-- `A` with the edge `pq`, which is a loop if `p = q`. -/
def add (A : V → V → Prop) (p q x y : V) : Prop := A x y ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p)

/-- `A` without the edge `pq`. -/
def del (A : V → V → Prop) (p q x y : V) : Prop := A x y ∧ ¬ ((x = p ∧ y = q) ∨ (x = q ∧ y = p))

theorem deg_eq (A : V → V → Prop) (v : V) [DecidablePred (A v)] :
    deg A v = (univ.filter fun y => A v y).card + if A v v then 1 else 0 := by
  unfold deg
  rw [card_filter]
  congr!

omit [Fintype V] in
theorem add_symm {A : V → V → Prop} (hA : ∀ x y, A x y → A y x) (p q : V) :
    ∀ x y, add A p q x y → add A p q y x := by
  intro x y h; have := hA x y; unfold add at *; tauto

omit [Fintype V] in
theorem del_symm {A : V → V → Prop} (hA : ∀ x y, A x y → A y x) (p q : V) :
    ∀ x y, del A p q x y → del A p q y x := by
  intro x y h; have := hA x y; unfold del at *; tauto

open Classical in
theorem deg_add {A : V → V → Prop} (hA : ∀ x y, A x y → A y x) {p q : V} (h : ¬ A p q) (x : V) :
    deg (add A p q) x = deg A x + (if x = p then 1 else 0) + if x = q then 1 else 0 := by
  have key : ∀ y, (if add A p q x y then 1 else 0) =
      (if A x y then 1 else 0) + if (x = p ∧ y = q) ∨ (x = q ∧ y = p) then 1 else 0 := by
    intro y
    by_cases h1 : (x = p ∧ y = q) ∨ (x = q ∧ y = p)
    · have h2 : ¬ A x y := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact fun e => h (hA _ _ e)
      simp [add, h1, h2]
    · simp [add, h1]
  unfold deg
  rw [sum_congr rfl fun y _ => key y, key x, sum_add_distrib]
  have h3 : (∑ y, if (x = p ∧ y = q) ∨ (x = q ∧ y = p) then 1 else 0) +
      (if (x = p ∧ x = q) ∨ (x = q ∧ x = p) then 1 else 0) =
      (if x = p then 1 else 0) + if x = q then 1 else 0 := by
    by_cases h1 : x = p <;> by_cases h2 : x = q
    · subst h1; subst h2; simp
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  omega

open Classical in
theorem deg_del {A : V → V → Prop} (hA : ∀ x y, A x y → A y x) {p q : V} (h : A p q) (x : V) :
    deg (del A p q) x + (if x = p then 1 else 0) + (if x = q then 1 else 0) = deg A x := by
  rw [← deg_add (del_symm hA p q) (by simp [del])]
  congr 1
  funext x y
  have := hA p q h
  apply propext
  unfold add del
  constructor
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h.1
    · exact h
    · exact this
  · tauto

/-- One end of an edge can be moved from a vertex to another of smaller degree. -/
theorem transfer {A : V → V → Prop} (hA : ∀ x y, A x y → A y x) {u v : V} (huv : u ≠ v)
    (h : deg A v < deg A u) :
    ∃ B : V → V → Prop, (∀ x y, B x y → B y x) ∧ deg B u + 1 = deg A u ∧ deg B v = deg A v + 1 ∧
      ∀ x, x ≠ u → x ≠ v → deg B x = deg A x := by
  classical
  have glue : ∀ p q r s, A p q → ¬ del A p q r s →
      (∀ x, (if x = r then 1 else 0) + (if x = s then 1 else 0) + (if x = u then 1 else 0) =
        (if x = p then 1 else 0) + (if x = q then 1 else 0) + (if x = v then 1 else 0)) →
      ∃ B : V → V → Prop, (∀ x y, B x y → B y x) ∧ deg B u + 1 = deg A u ∧ deg B v = deg A v + 1 ∧
        ∀ x, x ≠ u → x ≠ v → deg B x = deg A x := by
    intro p q r s h1 h2 h3
    have h4 : ∀ x, deg (add (del A p q) r s) x + (if x = u then 1 else 0) =
        deg A x + if x = v then 1 else 0 := by
      intro x
      have a1 := deg_add (del_symm hA p q) h2 x
      have a2 := deg_del hA h1 x
      have a3 := h3 x
      omega
    refine ⟨_, add_symm (del_symm hA p q) r s, ?_, ?_, fun x hx hx' => ?_⟩
    · have := h4 u; rw [if_pos rfl, if_neg huv] at this; omega
    · have := h4 v; rw [if_pos rfl, if_neg huv.symm] at this; omega
    · have := h4 x; rw [if_neg hx, if_neg hx'] at this; omega
  by_cases c1 : ∃ w, w ≠ u ∧ w ≠ v ∧ A u w ∧ ¬ A v w
  · obtain ⟨w, _, _, h3, h4⟩ := c1
    exact glue u w v w h3 (fun e => h4 e.1) (fun x => by omega)
  by_cases c2 : A u u ∧ ¬ A v v
  · by_cases c3 : A u v
    · exact glue u v v v c3 (fun e => c2.2 e.1) (fun x => by omega)
    · exact glue u u u v c2.1 (fun e => c3 e.1) (fun x => by omega)
  · exfalso
    push Not at c1 c2
    have h1 : (∑ y, if A u y then 1 else 0) ≤ ∑ y, if A v y then 1 else 0 := by
      rw [← Equiv.sum_comp (Equiv.swap u v) fun y => if A v y then 1 else 0]
      refine sum_le_sum fun y _ => ?_
      have : A u y → A v (Equiv.swap u v y) := by
        intro hy
        by_cases e1 : y = u
        · subst e1; rw [Equiv.swap_apply_left]; exact c2 hy
        · by_cases e2 : y = v
          · subst e2; rw [Equiv.swap_apply_right]; exact hA _ _ hy
          · rw [Equiv.swap_apply_of_ne_of_ne e1 e2]; exact c1 y e1 e2 hy
      split_ifs <;> first | omega | tauto
    unfold deg at h
    split_ifs at h <;> first | omega | tauto

/-- A loop can be moved to a vertex of the same or larger degree. The degrees do not change. -/
theorem move_loop {A : V → V → Prop} (hA : ∀ x y, A x y → A y x) {u v : V} (hv : A v v) (hu : ¬ A u u)
    (h : deg A v ≤ deg A u) :
    ∃ B : V → V → Prop, (∀ x y, B x y → B y x) ∧ (∀ x, deg B x = deg A x) ∧
      ∀ x, B x x ↔ x = u ∨ (A x x ∧ x ≠ v) := by
  classical
  have huv : u ≠ v := by rintro rfl; exact hu hv
  have two : 1 < (univ.filter fun w => w ≠ v ∧ A u w ∧ ¬ A v w).card := by
    have h1 : (∑ y, if A u y then 1 else 0) + 0 = deg A u := by simp [deg, hu]
    have h2 : (∑ y, if A v y then 1 else 0) + 1 = deg A v := by simp [deg, hv]
    have h3 : ∀ y, (if A u y then 1 else 0) + (if y = v then 1 else 0) ≤
        (if A v y then 1 else 0) + (if y ≠ v ∧ A u y ∧ ¬ A v y then 1 else 0) +
          (if y = v then (if A u v then 1 else 0) else 0) := by
      intro y
      by_cases e : y = v
      · subst e; simp [hv]
      · by_cases e1 : A u y <;> by_cases e2 : A v y <;> simp [e, e1, e2]
    have h4 := sum_le_sum fun y (_ : y ∈ (univ : Finset V)) => h3 y
    have h5 : ∀ y, (if A v y then 1 else 0) = (if A v y ∧ y ≠ u then 1 else 0) +
        if y = u then (if A u v then 1 else 0) else 0 := by
      intro y
      by_cases e : y = u
      · subst e
        have : A v y ↔ A y v := ⟨hA _ _, hA _ _⟩
        simp [this]
      · simp [e]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← card_filter] at h4
    simp only [← card_filter] at h1 h2
    by_contra hc
    -- the neighbor `u` of `v` is not a neighbor of itself
    have h6 : (univ.filter fun y => A u y).card + 1 + (if A u v then 1 else 0) ≤
        (univ.filter fun y => A v y).card +
          (univ.filter fun w => w ≠ v ∧ A u w ∧ ¬ A v w).card + (if A u v then 1 else 0) := by
      by_cases e : A u v
      · have h7 : ∀ y, (if A u y then 1 else 0) + (if y = v then 1 else 0) + (if y = u then 1 else 0) ≤
            (if A v y then 1 else 0) + (if y ≠ v ∧ A u y ∧ ¬ A v y then 1 else 0) +
              (if y = v then 1 else 0) := by
          intro y
          by_cases e3 : y = v
          · subst e3; simp [hv, huv.symm, e]
          · by_cases e4 : y = u
            · subst e4; simp [hu, hA _ _ e, e3]
            · by_cases e1 : A u y <;> by_cases e2 : A v y <;> simp [e3, e4, e1, e2]
        have h8 := sum_le_sum fun y (_ : y ∈ (univ : Finset V)) => h7 y
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← card_filter] at h8
        simp only [e, if_true]
        omega
      · simp only [e, if_false] at h4 ⊢
        omega
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 two
  simp only [mem_filter, mem_univ, true_and] at hx hy
  have hxu : x ≠ u := by rintro rfl; exact hu hx.2.1
  have hyu : y ≠ u := by rintro rfl; exact hu hy.2.1
  let A1 := del A u x
  have s1 := del_symm hA u x
  let A2 := del A1 u y
  have s2 := del_symm s1 u y
  let A3 := del A2 v v
  have s3 := del_symm s2 v v
  let A4 := add A3 u u
  have s4 := add_symm s3 u u
  let A5 := add A4 v x
  have s5 := add_symm s4 v x
  have d1 := deg_del hA hx.2.1
  have d2 := deg_del s1 (p := u) (q := y) (by simp [del, hy.2.1, hxy.symm, hxu.symm])
  have d3 := deg_del s2 (p := v) (q := v) (by simp [del, hv, huv.symm])
  have d4 := deg_add s3 (p := u) (q := u) (by simp [del, hu])
  have d5 := deg_add s4 (p := v) (q := x) (by simp [del, add, hx.2.2, huv.symm])
  have d6 := deg_add s5 (p := v) (q := y) (by simp [del, add, hy.2.2, huv.symm, hxy.symm, hy.1])
  refine ⟨_, add_symm s5 v y, fun z => ?_, fun z => ?_⟩
  · have := d1 z; have := d2 z; have := d3 z; have := d4 z; have := d5 z; have := d6 z
    omega
  · have := hx.1
    have := hy.1
    simp only [add, del]
    constructor
    · rintro (((⟨⟨⟨h1, _⟩, _⟩, h2⟩ | h1) | h1) | h1)
      · exact Or.inr ⟨h1, fun e => h2 (Or.inl ⟨e, e⟩)⟩
      · exact Or.inl (by tauto)
      · rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (h2.symm.trans h1) hx.1
        · exact absurd (h1.symm.trans h2) hx.1
      · rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (h2.symm.trans h1) hy.1
        · exact absurd (h1.symm.trans h2) hy.1
    · rintro (rfl | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · refine Or.inl (Or.inl (Or.inl ⟨⟨⟨h1, ?_⟩, ?_⟩, ?_⟩))
        · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
          · exact hxu (h4.symm.trans h3)
          · exact hxu (h3.symm.trans h4)
        · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
          · exact hyu (h4.symm.trans h3)
          · exact hyu (h3.symm.trans h4)
        · rintro (⟨h3, _⟩ | ⟨h3, _⟩) <;> exact h2 h3

end Graphs

/-- Some graph on `M` vertices with at most one loop at each has degrees `f 0, ..., f (M - 1)`. -/
def Realizable (M : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ A : Fin M → Fin M → Prop, (∀ x y, A x y → A y x) ∧ ∀ v, deg A v = f v

/-- If the degrees do not increase, the loops can be placed on the first `j` vertices, for some `j`. -/
theorem loops_first {M : ℕ} {f : ℕ → ℕ} (hf : Antitone f) (h : Realizable M f) :
    ∃ j, ∃ A : Fin M → Fin M → Prop, (∀ x y, A x y → A y x) ∧ (∀ v, deg A v = f v) ∧
      ∀ v : Fin M, A v v ↔ (v : ℕ) < j := by
  classical
  let P : ℕ → Prop := fun m => ∃ A : Fin M → Fin M → Prop, (∀ x y, A x y → A y x) ∧ (∀ v, deg A v = f v) ∧
    ∑ v : Fin M, (if A v v then (v : ℕ) else 0) = m
  have hP : ∃ m, P m := by obtain ⟨A, h1, h2⟩ := h; exact ⟨_, A, h1, h2, rfl⟩
  obtain ⟨A, h1, h2, h3⟩ := Nat.find_spec hP
  have down : ∀ u v : Fin M, u < v → A v v → A u u := by
    intro u v huv hv
    by_contra hu
    obtain ⟨B, b1, b2, b3⟩ := move_loop h1 hv hu (by rw [h2, h2]; exact hf (by exact_mod_cast huv.le))
    refine Nat.find_min hP (m := ∑ v : Fin M, if B v v then (v : ℕ) else 0) ?_
      ⟨B, b1, fun x => by rw [b2, h2], rfl⟩
    rw [← h3]
    have e : (∑ x : Fin M, if B x x then (x : ℕ) else 0) + (v : ℕ) =
        (∑ x : Fin M, if A x x then (x : ℕ) else 0) + (u : ℕ) := by
      have s1 : (v : ℕ) = ∑ x : Fin M, if x = v then (x : ℕ) else 0 := by simp
      have s2 : (u : ℕ) = ∑ x : Fin M, if x = u then (x : ℕ) else 0 := by simp
      conv_lhs => rw [s1]
      conv_rhs => rw [s2]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have hne := huv.ne
      by_cases e1 : x = u
      · subst e1; simp [b3, hu, hne]
      · by_cases e2 : x = v
        · subst e2; simp [b3, hv, hne.symm]
        · simp [b3, e1, e2]
    have : (u : ℕ) < v := huv
    omega
  refine ⟨(univ.filter fun v => A v v).card, A, h1, h2, fun v => ?_⟩
  constructor
  · intro hv
    have : (Finset.Iic v).card ≤ (univ.filter fun v => A v v).card := card_le_card fun u hu => by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases (mem_Iic.1 hu).eq_or_lt with rfl | h
      · exact hv
      · exact down u v h hv
    rw [Fin.card_Iic] at this
    omega
  · intro hv
    by_contra hc
    have : (univ.filter fun v => A v v).card ≤ (Finset.Iio v).card := card_le_card fun u hu => by
      rw [mem_Iio]
      have hu := (mem_filter.1 hu).2
      by_contra h
      rcases (not_lt.1 h).eq_or_lt with rfl | h
      · exact hc hu
      · exact hc (down v u h hu)
    rw [Fin.card_Iio] at this
    omega

/-- The slack: the sum of `λ'_k - λ_k + 1` over the first `i + 1` indices. -/
def slack (μ : YoungDiagram) (i : ℕ) : ℤ := ∑ k ∈ range (i + 1), ((μ.colLen k : ℤ) - μ.rowLen k + 1)

theorem eq_of_lt_iff {a b : ℕ} (h : ∀ x, x < a ↔ x < b) : a = b :=
  le_antisymm (by by_contra hc; have := (h b).1 (by omega); omega)
    (by by_contra hc; have := (h a).2 (by omega); omega)

theorem mem_row (l : YoungDiagram) (i j : ℕ) : (i, j) ∈ l ↔ j < l.rowLen i :=
  YoungDiagram.mem_iff_lt_rowLen

theorem mem_col (l : YoungDiagram) (i j : ℕ) : (i, j) ∈ l ↔ i < l.colLen j :=
  YoungDiagram.mem_iff_lt_colLen

theorem row_col (μ : YoungDiagram) (i k : ℕ) : k < μ.rowLen i ↔ i < μ.colLen k := by
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]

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

theorem gr_of_moveUp {M : ℕ} (hM : μ.colLen 0 ≤ M) (hg : Realizable M (moveUp μ r c a b h).rowLen) :
    Realizable M μ.rowLen := by
  obtain ⟨A, hA, hG⟩ := hg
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
  have e1 : deg A u = (moveUp μ r c a b h).rowLen a := hG u
  have e2 : deg A v = (moveUp μ r c a b h).rowLen r := hG v
  obtain ⟨B, hB, g1, g2, g3⟩ := transfer hA huv (by omega)
  refine ⟨B, hB, fun x => ?_⟩
  by_cases hx : x = u
  · subst hx; simp only [u] at *; omega
  · by_cases hx' : x = v
    · subst hx'; simp only [v] at *; omega
    · rw [g3 x hx hx', hG x]
      have := rowLen_moveUp h x
      rw [if_neg (fun e => hx' (Fin.ext e)), if_neg (fun e => hx (Fin.ext e))] at this
      omega

end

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

theorem slack_zero (μ : YoungDiagram) : slack μ 0 = μ.colLen 0 - μ.rowLen 0 + 1 := by
  simp [slack]

theorem slack_succ (μ : YoungDiagram) (i : ℕ) :
    slack μ (i + 1) = slack μ i + (μ.colLen (i + 1) - μ.rowLen (i + 1) + 1) := by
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
  have h2 : slack μ (d - 1) = (∑ k ∈ range d, μ.colLen k : ℕ) - (∑ k ∈ range d, μ.rowLen k : ℕ) + d := by
    unfold slack
    rw [Nat.sub_add_cancel h0, sum_add_distrib, sum_sub_distrib]
    push_cast
    simp
  obtain ⟨m, hm⟩ := he
  obtain ⟨q, hq⟩ := Nat.even_mul_succ_self d
  have h3 : d * d + d = q + q := by rw [← hq]; ring
  rw [Int.even_iff, h2]
  omega

/-! ### All slacks zero -/

theorem gr_base {M : ℕ} (hM : μ.colLen 0 ≤ M) (h0 : ∀ i < d, μ.rowLen i = μ.colLen i + 1) :
    Realizable M μ.rowLen := by
  classical
  refine ⟨fun x y => ((x : ℕ) ≤ y ∧ ((y : ℕ), (x : ℕ)) ∈ μ) ∨ ((y : ℕ) ≤ x ∧ ((x : ℕ), (y : ℕ)) ∈ μ),
    fun _ _ h => h.symm, fun v => ?_⟩
  have hv := μ.colLen_anti 0 v (Nat.zero_le _)
  have hvd := hd v
  rw [deg_eq]
  have e : (univ.filter fun y : Fin M => ((v : ℕ) ≤ y ∧ ((y : ℕ), (v : ℕ)) ∈ μ) ∨
      ((y : ℕ) ≤ v ∧ ((v : ℕ), (y : ℕ)) ∈ μ)).map Fin.valEmbedding =
      range (min v (μ.rowLen v)) ∪ Ico (v : ℕ) (μ.colLen v) := by
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_union, mem_range, mem_Ico]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hw with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨a, (mem_col _ _ _).1 b⟩
      · rcases a.eq_or_lt with a | a
        · rw [a] at b ⊢; exact Or.inr ⟨le_rfl, (mem_col _ _ _).1 b⟩
        · exact Or.inl (lt_min a ((mem_row _ _ _).1 b))
    · rintro (a | ⟨a, b⟩)
      · exact ⟨⟨y, by omega⟩, Or.inr ⟨by simp only; omega, (mem_row _ _ _).2 (by simp only; omega)⟩, rfl⟩
      · exact ⟨⟨y, by omega⟩, Or.inl ⟨a, (mem_col _ _ _).2 b⟩, rfl⟩
  rw [← card_map Fin.valEmbedding, e, card_union_of_disjoint, card_range, Nat.card_Ico]
  · by_cases hvd' : (v : ℕ) < d
    · have h1 := h0 v hvd'
      have := row_ge hd hvd'
      have := col_ge hd hvd'
      rw [if_pos (Or.inl ⟨le_rfl, hvd.1 hvd'⟩)]
      omega
    · have := row_le hd (not_lt.1 hvd')
      have := col_le hd (not_lt.1 hvd')
      rw [if_neg (by rintro (h | h) <;> exact hvd' (hvd.2 h.2))]
      omega
  · refine disjoint_left.2 fun y h1 h2 => ?_
    have := mem_range.1 h1
    have := (mem_Ico.1 h2).1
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
  have hbig : μ.rowLen i₀ ≤ μ.colLen i₀ := by
    cases i₀ with
    | zero => rw [slack_zero] at hpos; omega
    | succ j => rw [slack_succ, hmin j (by omega)] at hpos; omega
  have hrow : ∀ j, j + 1 = i₀ → μ.rowLen i₀ < μ.rowLen j := by
    intro j hj
    have h1 := μ.colLen_anti j i₀ (by omega)
    have h2 : μ.rowLen j = μ.colLen j + 1 := by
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
    have hcz : μ.colLen z + 2 ≤ μ.rowLen z := by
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
    have k1 : ∀ x y, y < μ.rowLen x ↔ x < μ.colLen y := row_col μ
    have q1 := col_ge hd (i := d - 1) (by omega)
    -- row `r` is the last one of column `d - 1`
    obtain ⟨r, hr⟩ : ∃ r, μ.colLen (d - 1) = r + 1 := ⟨μ.colLen (d - 1) - 1, by omega⟩
    have q2 := (k1 r (d - 1)).2 (by omega)
    obtain ⟨c, hrc⟩ : ∃ c, μ.rowLen r = c + 1 := ⟨μ.rowLen r - 1, by omega⟩
    have hcr : μ.colLen c = r + 1 := by
      have a1 := (k1 r c).1 (by omega)
      have a2 := μ.colLen_anti (d - 1) c (by omega)
      omega
    have hir : i₀ < r := by
      by_contra hcon
      obtain rfl : i₀ = r := by omega
      have e : i₀ = d - 1 := by omega
      rw [← e] at hlast hr
      cases i₀ with
      | zero => rw [slack_zero] at hlast; omega
      | succ j => rw [slack_succ, hmin j (by omega)] at hlast; omega
    have hcol : μ.colLen (μ.rowLen i₀) = i₀ := by
      have a1 : ¬ i₀ < μ.colLen (μ.rowLen i₀) := fun e => by
        have := (k1 i₀ (μ.rowLen i₀)).2 e; omega
      by_contra hcon
      have := (k1 (i₀ - 1) (μ.rowLen i₀)).1 (hrow (i₀ - 1) (by omega))
      omega
    have h : Movable μ r c i₀ (μ.rowLen i₀) := ⟨hrc, hcr, rfl, hcol, hir⟩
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
      obtain rfl : i = d - 1 := by omega
      exact hlast
    split_ifs <;> omega

end

theorem gr_of_slack (m : ℕ) : ∀ μ : YoungDiagram, ∑ z ∈ μ.cells, z.1 = m → ∀ M, μ.colLen 0 ≤ M →
    Even μ.card → (∀ i, (i, i) ∈ μ → 0 ≤ slack μ i) → Realizable M μ.rowLen := by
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

/-! ### Necessity and the inequalities of the theorem -/

/-- The first `j` columns, counted by rows. -/
theorem sum_col (μ : YoungDiagram) (j : ℕ) :
    ∑ k ∈ range j, μ.colLen k = ∑ i ∈ range (μ.colLen 0), min (μ.rowLen i) j := by
  classical
  have h1 : ∀ k ∈ range j, μ.colLen k = ∑ i ∈ range (μ.colLen 0), if k < μ.rowLen i then 1 else 0 := by
    intro k _
    rw [← card_filter]
    conv_lhs => rw [← card_range (μ.colLen k)]
    congr 1
    ext i
    have := μ.colLen_anti 0 k (Nat.zero_le _)
    rw [mem_filter, mem_range, mem_range, row_col]
    omega
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  conv_rhs => rw [← card_range (min (μ.rowLen i) j)]
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  omega

theorem necessary (hg : Realizable (μ.colLen 0) μ.rowLen) (j : ℕ) (hj : j ≤ μ.colLen 0) :
    ∑ k ∈ range j, μ.rowLen k ≤ ∑ k ∈ range j, μ.colLen k + j := by
  classical
  obtain ⟨A, hA, hd⟩ := hg
  let S : Finset (Fin (μ.colLen 0)) := univ.filter fun v => (v : ℕ) < j
  have hS : S.map Fin.valEmbedding = range j := by
    ext x
    simp only [S, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  have hcard : S.card = j := by rw [← card_map Fin.valEmbedding, hS, card_range]
  have h1 : ∑ k ∈ range j, μ.rowLen k = ∑ v ∈ S, deg A v := by
    rw [← hS, sum_map]
    exact sum_congr rfl fun v _ => (hd v).symm
  rw [h1, sum_col, ← Fin.sum_univ_eq_sum_range (fun i => min (μ.rowLen i) j)]
  unfold deg
  rw [sum_add_distrib, sum_comm]
  refine Nat.add_le_add (sum_le_sum fun y _ => le_min ?_ ?_) ?_
  · rw [← hd y, deg]
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine (sum_le_sum_of_subset (subset_univ S)).trans (sum_le_sum fun x _ => ?_)
    have := hA x y
    split_ifs <;> first | omega | tauto
  · rw [← card_filter]
    exact (card_filter_le _ _).trans hcard.le
  · rw [← card_filter]
    exact (card_filter_le _ _).trans hcard.le

/-- **The theorem of Cairns and Mendan.** The rows of `μ` are the parts of a partition of an even number, and
`μ.colLen 0` is the number of parts. -/
theorem cairns_mendan (μ : YoungDiagram) (he : Even μ.card) :
    Realizable (μ.colLen 0) μ.rowLen ↔ ∀ j, 1 ≤ j → j ≤ μ.colLen 0 →
      ∑ i ∈ range j, μ.rowLen i ≤ j * (j + 1) + ∑ i ∈ Ico j (μ.colLen 0), min (μ.rowLen i) j := by
  obtain ⟨d, hd⟩ := exists_durfee μ
  have hdk : d ≤ μ.colLen 0 := by
    by_contra hc
    have := (mem_col μ _ _).1 ((hd (μ.colLen 0)).1 (by omega))
    have := μ.colLen_anti 0 (μ.colLen 0) (Nat.zero_le _)
    omega
  have small : ∀ j ≤ d, ∑ k ∈ range j, μ.colLen k = j * j + ∑ i ∈ Ico j (μ.colLen 0), min (μ.rowLen i) j := by
    intro j hj
    rw [sum_col, ← sum_range_add_sum_Ico _ (hj.trans hdk)]
    congr 1
    rw [sum_congr rfl fun i hi => (min_eq_right (hj.trans (row_ge hd (by have := mem_range.1 hi; omega))) :
      min (μ.rowLen i) j = j)]
    simp
  have hsl : ∀ i, slack μ i = (∑ k ∈ range (i + 1), μ.colLen k : ℕ) -
      (∑ k ∈ range (i + 1), μ.rowLen k : ℕ) + (i + 1 : ℕ) := by
    intro i
    unfold slack
    rw [sum_add_distrib, sum_sub_distrib]
    push_cast
    simp
  constructor
  · intro hg
    have key : ∀ j ≤ μ.colLen 0,
        ∑ i ∈ range j, μ.rowLen i ≤ j * (j + 1) + ∑ i ∈ Ico j (μ.colLen 0), min (μ.rowLen i) j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        by_cases hjd : j + 1 ≤ d
        · have := necessary hg (j + 1) hj
          rw [small _ hjd] at this
          linarith
        · have h1 := ih (by omega)
          have h2 := row_le hd (i := j) (by omega)
          rw [sum_eq_sum_Ico_succ_bot (by omega), min_eq_left h2] at h1
          have h3 : ∑ i ∈ Ico (j + 1) (μ.colLen 0), min (μ.rowLen i) j ≤
              ∑ i ∈ Ico (j + 1) (μ.colLen 0), min (μ.rowLen i) (j + 1) :=
            sum_le_sum fun i _ => by omega
          rw [sum_range_succ]
          nlinarith
    exact fun j _ hj => key j hj
  · intro h
    refine gr_of_slack _ μ rfl _ le_rfl he fun i hi => ?_
    have hid := (hd i).2 hi
    have h1 := h (i + 1) (by omega) (by omega)
    have h2 := small (i + 1) hid
    rw [hsl]
    have h3 : ∑ k ∈ range (i + 1), μ.rowLen k ≤ ∑ k ∈ range (i + 1), μ.colLen k + (i + 1) := by
      rw [h2]; linarith
    omega

end DegreesWithLoops
