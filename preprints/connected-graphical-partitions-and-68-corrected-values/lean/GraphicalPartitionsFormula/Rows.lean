import GraphicalPartitionsFormula.Durfee
import GraphicalPartitionsFormula.Proportion
import ConnectedGraphicalPartitions.Inequalities

/-!
# Partitions as lists of rows

A partition is the list of its parts, largest first. `above l k` is the length of the column `k`, and `conj l` is the
list of the columns. A partition of an even number is graphical if and only if its successive ranks satisfy the
inequalities of Nash-Williams, written with the list of its parts (`graphical_iff`).
-/

open Finset PartitionLists

set_option linter.unusedSimpArgs false

namespace GraphicalPartitionsFormula.Durfee

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem above_append (a b : List ℕ) (k : ℕ) : above (a ++ b) k = above a k + above b k := by
  simp [above, List.countP_append]

theorem above_replicate (n a k : ℕ) : above (List.replicate n a) k = if k < a then n else 0 := by
  simp only [above, List.countP_replicate, decide_eq_true_eq]

theorem above_cons (a : ℕ) (x : List ℕ) (k : ℕ) : above (a :: x) k = (if k < a then 1 else 0) + above x k := by
  have := above_append [a] x k
  simp only [List.singleton_append] at this
  rw [this]
  simp [above]

theorem headD_eq_getD (l : List ℕ) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl

theorem getD_le_head {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (i : ℕ) : l.getD i 0 ≤ l.headD 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp
  | some x => exact Pairs.le_head hl (List.mem_of_getElem? h)

/-- For a decreasing list, the column `k` is longer than `i` if and only if the row `i` is longer than `k`. -/
theorem lt_above {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (i k : ℕ) : i < above l k ↔ k < l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [above]
  | cons a r ih =>
    rw [above_cons]
    by_cases hk : k < a
    · cases i with
      | zero => simp [hk]
      | succ i =>
        simp only [hk, ite_true, List.getD_cons_succ]
        rw [← ih hl.of_cons]
        omega
    · have h0 : above r k = 0 := List.countP_eq_zero.2 fun y hy h => by
        have := List.rel_of_pairwise_cons hl hy
        simp only [decide_eq_true_eq] at h
        omega
      rw [if_neg hk, h0]
      have := getD_le_head hl i
      simp only [List.headD_cons] at this
      constructor
      · intro h; omega
      · intro h; omega

theorem getD_anti {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) {i j : ℕ} (h : i ≤ j) : l.getD j 0 ≤ l.getD i 0 := by
  by_contra hc
  push_neg at hc
  have h1 := (lt_above hl j (l.getD i 0)).2 hc
  have h2 := (lt_above hl i (l.getD i 0)).1 (by omega)
  omega

theorem eq_of_lt_iff {a b : ℕ} (h : ∀ i, i < a ↔ i < b) : a = b := by
  by_contra hc
  rcases Nat.lt_or_gt_of_ne hc with hc | hc
  · exact absurd ((h a).2 hc) (lt_irrefl a)
  · exact absurd ((h b).1 hc) (lt_irrefl b)

/-! ### The columns -/

/-- The lengths of the columns. -/
def conj (l : List ℕ) : List ℕ := (List.range (l.headD 0)).map (above l)

theorem length_conj (l : List ℕ) : (conj l).length = l.headD 0 := by simp [conj]

theorem getD_conj {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (k : ℕ) : (conj l).getD k 0 = above l k := by
  by_cases hk : k < l.headD 0
  · rw [List.getD_eq_getElem _ _ (by rw [length_conj]; exact hk)]
    simp [conj]
  · rw [List.getD_eq_default _ _ (by rw [length_conj]; omega)]
    symm
    refine List.countP_eq_zero.2 fun y hy h => ?_
    have := Pairs.le_head hl hy
    simp only [decide_eq_true_eq] at h
    omega

theorem conj_sorted (l : List ℕ) : (conj l).Pairwise (· ≥ ·) :=
  List.pairwise_map.2 ((List.pairwise_lt_range (n := l.headD 0)).imp fun h => above_anti l h.le)

theorem conj_pos {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) : ∀ x ∈ conj l, 0 < x := by
  intro x hx
  simp only [conj, List.mem_map, List.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  exact (lt_above hl 0 k).2 (by rw [← headD_eq_getD]; exact hk)

theorem sum_conj {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) : (conj l).sum = l.sum := by
  rw [conj, lsum_range, sum_above, sum_min_eq _ fun y hy => Pairs.le_head hl hy]

theorem headD_conj {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (hp : ∀ x ∈ l, 0 < x) :
    (conj l).headD 0 = l.length := by
  rw [headD_eq_getD, getD_conj hl, above, List.countP_eq_length.2 fun x hx => by simpa using hp x hx]

theorem countP_range_lt (c h : ℕ) : (List.range h).countP (· < c) = min c h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
    split_ifs <;> omega

theorem above_conj {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (i : ℕ) : above (conj l) i = l.getD i 0 := by
  rw [above, conj, List.countP_map]
  have : (List.range (l.headD 0)).countP ((fun x => decide (i < x)) ∘ above l) =
      (List.range (l.headD 0)).countP (· < l.getD i 0) :=
    List.countP_congr fun k _ => by simp only [Function.comp, decide_eq_true_eq]; exact lt_above hl i k
  rw [this, countP_range_lt, min_eq_left (getD_le_head hl i)]

theorem ext_getD {a b : List ℕ} (hlen : a.length = b.length) (h : ∀ i, a.getD i 0 = b.getD i 0) : a = b := by
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have := h i
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem conj_conj {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (hp : ∀ x ∈ l, 0 < x) : conj (conj l) = l :=
  ext_getD (by rw [length_conj, headD_conj hl hp]) fun i => by rw [getD_conj (conj_sorted l), above_conj hl]

/-! ### The Durfee square -/

theorem filter_range_down (P : ℕ → Prop) [DecidablePred P] (hP : ∀ i j, i ≤ j → P j → P i) (L : ℕ) :
    ∀ i, i < ((List.range L).filter fun x => decide (P x)).length ↔ i < L ∧ P i := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hL : P L
    · have hlen : ((List.range L).filter fun x => decide (P x)).length = L :=
        eq_of_lt_iff fun i => by rw [ih]; exact ⟨fun h => h.1, fun h => ⟨h, hP i L h.le hL⟩⟩
      intro i
      simp only [List.filter_cons, hL, decide_true, ite_true, List.filter_nil, List.length_singleton, hlen]
      exact ⟨fun h => ⟨h, hP i L (by omega) hL⟩, fun h => h.1⟩
    · intro i
      simp only [List.filter_cons, hL, decide_false, Bool.false_eq_true, ite_false, List.filter_nil,
        List.length_nil, add_zero, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hc
        exact hL (by rwa [show i = L by omega] at h2)

/-- The side of the Durfee square. -/
def durf (l : List ℕ) : ℕ := ((List.range l.length).filter fun i => decide (i < l.getD i 0)).length

theorem lt_durf {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (i : ℕ) : i < durf l ↔ i < l.getD i 0 := by
  rw [durf, filter_range_down (fun i => i < l.getD i 0)
    (fun i j hij hj => lt_of_le_of_lt hij (lt_of_lt_of_le hj (getD_anti hl hij)))]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [List.getD_eq_default _ _ (by omega)] at h
    omega

/-! ### The inequalities of Nash-Williams -/

/-- The successive ranks of the partition with parts `l` are not negative. -/
def NWL (l : List ℕ) : Prop :=
  ∀ i, i < l.getD i 0 → 0 ≤ ∑ k ∈ range (i + 1), ((above l k : ℤ) - l.getD k 0 - 1)

end GraphicalPartitionsFormula.Durfee

namespace GraphicalPartitionsFormula

open Durfee

theorem graphical_iff (n : ℕ) (p : Nat.Partition (2 * n)) : Graphical p ↔ NWL (toList p) := by
  have e1 : Graphical p ↔ ConnectedGraphicalPartitions.Graphical p := Iff.rfl
  rw [e1, ConnectedGraphicalPartitions.graphical_iff_gr]
  have e2 : Diagram.Graphical (ConnectedGraphicalPartitions.diagram p) ↔
      ConnectedGraphicalPartitions.Diagram.Gr p.parts.card (ConnectedGraphicalPartitions.part p) := by
    unfold Diagram.Graphical Diagram.Realizes
    rw [ConnectedGraphicalPartitions.col_zero p]
    simp only [ConnectedGraphicalPartitions.row_diagram]
    rfl
  rw [← e2, Diagram.nashWilliams _ (by rw [ConnectedGraphicalPartitions.card_diagram]; exact even_two_mul n)]
  have hl : (toList p).Pairwise (· ≥ ·) := (isPart_toList p).1
  have hrow : ∀ i, (ConnectedGraphicalPartitions.diagram p).rowLen i = (toList p).getD i 0 :=
    fun i => ConnectedGraphicalPartitions.row_diagram p i
  have hcol : ∀ k, (ConnectedGraphicalPartitions.diagram p).colLen k = above (toList p) k := fun k =>
    eq_of_lt_iff fun i => by rw [ConnectedGraphicalPartitions.lt_col, lt_above hl]; rfl
  unfold NWL
  simp only [YoungDiagram.mem_iff_lt_rowLen, Diagram.slack, hcol, hrow]

open Classical in
theorem g_eq (n : ℕ) : g n = ((gen (2 * n) (2 * n)).toFinset.filter fun l => NWL l).card := by
  rw [g, ← Finset.card_map ⟨PartitionLists.toList, toList_injective⟩]
  congr 1
  ext l
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, List.mem_toFinset, mem_gen]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨isPart_toList p, (graphical_iff n p).1 hp⟩
  · rintro ⟨hl, hq⟩
    exact ⟨ofList l hl, (graphical_iff n _).2 (by rwa [toList_ofList]), toList_ofList l hl⟩

end GraphicalPartitionsFormula
