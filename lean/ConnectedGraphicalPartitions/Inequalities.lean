import ConnectedGraphicalPartitions.Criterion
import ConnectedGraphicalPartitions.ErdosGallai

/-!
# The connected graphical partitions by the inequalities of Erdős and Gallai

The theorem of Erdős and Gallai with the parts of a partition in decreasing order, and the count of the connected
graphical partitions of `2n` as the partitions that satisfy its inequalities and have at most `n + 1` parts.
-/

open Finset SimpleGraph

namespace ConnectedGraphicalPartitions

/-- The part of `p` with index `i` in decreasing order, from 0. It is 0 when there are no more parts. -/
def part {N : ℕ} (p : Nat.Partition N) (i : ℕ) : ℕ := (p.parts.sort (· ≥ ·)).getD i 0

/-- The inequalities of Erdős and Gallai: for `1 ≤ k ≤ L`, where `L` is the number of parts, the sum of the first `k` parts
is at most `k(k-1)` plus the sum of `min(d, k)` over the other parts `d`. -/
def ErdosGallai {N : ℕ} (p : Nat.Partition N) : Prop :=
  ∀ k, 1 ≤ k → k ≤ p.parts.card →
    ∑ i ∈ range k, part p i ≤ k * (k - 1) + ∑ i ∈ Ico k p.parts.card, min (part p i) k

section
variable {N : ℕ} (p : Nat.Partition N)

theorem part_eq {i : ℕ} (hi : i < p.parts.card) :
    part p i = (p.parts.sort (· ≥ ·))[i]'(by simpa using hi) := by
  simp [part, List.getD_eq_getElem?_getD, hi]

theorem part_zero {i : ℕ} (hi : p.parts.card ≤ i) : part p i = 0 := by
  simp [part, List.getD_eq_getElem?_getD, hi]

theorem part_pos {i : ℕ} (hi : i < p.parts.card) : 0 < part p i := by
  rw [part_eq p hi]
  exact p.parts_pos ((Multiset.mem_sort (· ≥ ·)).1 (List.getElem_mem _))

theorem part_anti : Antitone (part p) := by
  intro i j hij
  rcases lt_or_ge j p.parts.card with hj | hj
  · rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · rw [part_eq p hj, part_eq p (hij.trans_lt hj)]
      exact List.pairwise_iff_getElem.1 (Multiset.pairwise_sort p.parts (· ≥ ·)) i j _ _ hlt
  · rw [part_zero p hj]
    exact Nat.zero_le _

theorem map_part : (univ : Finset (Fin p.parts.card)).val.map (fun v : Fin p.parts.card => part p v) = p.parts := by
  have h : (p.parts.sort (· ≥ ·)).length = p.parts.card := Multiset.length_sort ..
  conv_rhs => rw [← Multiset.sort_eq p.parts (· ≥ ·)]
  rw [Fin.univ_val_map, Multiset.coe_eq_coe]
  refine List.Perm.of_eq (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  rw [List.getElem_ofFn]
  exact part_eq p (by simpa using h1)

/-- Two functions with the same values, counted with multiplicity, differ in a permutation. -/
theorem exists_perm {α : Type} [Fintype α] {f g : α → ℕ}
    (h : (univ : Finset α).val.map f = (univ : Finset α).val.map g) : ∃ e : α ≃ α, ∀ a, g (e a) = f a := by
  classical
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {a // g a = c} := by
    intro c
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card_def, eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), fun a => Equiv.ofFiberEquiv_map _ a⟩

theorem graphical_iff_gr : Graphical p ↔ Diagram.Gr p.parts.card (part p) := by
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨e, he⟩ := exists_perm ((map_part p).trans hG.symm)
    refine ⟨G.comap e, fun v => ?_⟩
    rw [← he v]
    have : (G.comap e).neighborSet v = e ⁻¹' G.neighborSet (e v) := by ext; simp
    rw [this, ← Equiv.image_symm_eq_preimage, Set.ncard_image_of_injective _ e.symm.injective]
  · rintro ⟨G, hG⟩
    refine ⟨G, ?_⟩
    exact (Multiset.map_congr rfl fun v _ => hG v).trans (map_part p)

/-- The Young diagram of a partition. -/
def diagram : YoungDiagram := Diagram.ofRows (part p) (part_anti p) p.parts.card

theorem row_diagram (i : ℕ) : (diagram p).rowLen i = part p i :=
  Diagram.rowLen_ofRows _ _ _ (fun _ h => part_zero p h) i

theorem lt_col (i k : ℕ) : i < (diagram p).colLen k ↔ k < part p i := by
  rw [← Diagram.row_col, row_diagram]

theorem col_zero : (diagram p).colLen 0 = p.parts.card := by
  refine Nat.le_antisymm ?_ ?_ <;> by_contra hc
  · have := (lt_col p p.parts.card 0).1 (by omega)
    rw [part_zero p le_rfl] at this
    omega
  · have := (lt_col p ((diagram p).colLen 0) 0).2 (part_pos p (by omega))
    omega

theorem col_le_card (k : ℕ) : (diagram p).colLen k ≤ p.parts.card := by
  by_contra hc
  have := (lt_col p p.parts.card k).1 (by omega)
  rw [part_zero p le_rfl] at this
  omega

theorem card_diagram : (diagram p).card = N := by
  rw [Diagram.card_eq_sum _ _ (col_zero p).le]
  simp only [row_diagram]
  rw [← Fin.sum_univ_eq_sum_range (part p)]
  exact (congrArg Multiset.sum (map_part p)).trans p.parts_sum

/-- The cells in the first `k` columns, below the row `k`, by rows and by columns. -/
theorem sum_min (k : ℕ) : ∑ i ∈ Ico k p.parts.card, min (part p i) k =
    ∑ j ∈ range k, ((diagram p).colLen j - k) := by
  have h1 : ∀ i, min (part p i) k = ∑ j ∈ range k, if j < part p i then 1 else 0 := by
    intro i
    rw [← card_filter]
    have : (range k).filter (· < part p i) = range (min (part p i) k) := by ext; simp; omega
    rw [this, card_range]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter, ← Nat.card_Ico]
  congr 1
  ext i
  have := lt_col p i j
  have := col_le_card p j
  simp only [mem_filter, mem_Ico]
  omega

/-- The theorem of Erdős and Gallai for the parts of a partition of an even number. -/
theorem graphical_iff_erdosGallai (hN : Even N) : Graphical p ↔ ErdosGallai p := by
  obtain ⟨d, hd⟩ := Diagram.exists_durfee (diagram p)
  have hdL : d ≤ p.parts.card := by
    by_contra hc
    have h := (hd p.parts.card).1 (by omega)
    rw [YoungDiagram.mem_iff_lt_rowLen, row_diagram, part_zero p le_rfl] at h
    omega
  -- up to the side of the Durfee square, the inequality says that the slack is not negative
  have key : ∀ k, 1 ≤ k → k ≤ d → (0 ≤ Diagram.slack (diagram p) (k - 1) ↔
      ∑ i ∈ range k, part p i ≤ k * (k - 1) + ∑ i ∈ Ico k p.parts.card, min (part p i) k) := by
    intro k h1 hk
    have h2 : ∑ j ∈ range k, ((diagram p).colLen j - k) + k * k = ∑ j ∈ range k, (diagram p).colLen j := by
      have : k * k = ∑ _j ∈ range k, k := by simp
      rw [this, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have := Diagram.col_ge hd (i := j) (by have := mem_range.1 hj; omega)
      omega
    have h3 : k * (k - 1) + k = k * k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp; ring
    rw [sum_min, Diagram.slack, Nat.sub_add_cancel h1, sum_sub_distrib, sum_sub_distrib]
    simp only [row_diagram]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    zify at h2 h3 ⊢
    constructor <;> intro h <;> linarith
  have hgr : Graphical p ↔ ∀ i, (i, i) ∈ diagram p → 0 ≤ Diagram.slack (diagram p) i := by
    rw [graphical_iff_gr, ← Diagram.nashWilliams (diagram p) (by rwa [card_diagram])]
    have hrow : (diagram p).rowLen = part p := funext (row_diagram p)
    have : Diagram.Graphical (diagram p) ↔ Diagram.Gr ((diagram p).colLen 0) (diagram p).rowLen := Iff.rfl
    rw [this, col_zero, hrow]
  rw [hgr]
  constructor
  · intro h
    have low : ∀ k, 1 ≤ k → k ≤ d → _ := fun k h1 hk =>
      (key k h1 hk).1 (h (k - 1) ((hd _).1 (by omega)))
    intro k h1 hkL
    rcases le_or_gt k d with hk | hk
    · exact low k h1 hk
    -- beyond it, the parts are at most `d`
    have small : ∀ i, d ≤ i → part p i ≤ d := by
      intro i hi
      refine (part_anti p hi).trans ?_
      have := Diagram.row_le hd le_rfl
      rwa [row_diagram] at this
    have h0 : ∑ i ∈ range d, part p i ≤ d * (d - 1) + ∑ i ∈ Ico d p.parts.card, part p i := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp
      · refine (low d hpos le_rfl).trans (Nat.add_le_add_left (sum_le_sum fun i _ => min_le_left _ _) _)
    have h2 : ∑ i ∈ range k, part p i = ∑ i ∈ range d, part p i + ∑ i ∈ Ico d k, part p i :=
      (sum_range_add_sum_Ico _ hk.le).symm
    have h3 : ∑ i ∈ Ico d p.parts.card, part p i = ∑ i ∈ Ico d k, part p i + ∑ i ∈ Ico k p.parts.card, part p i :=
      (sum_Ico_consecutive _ hk.le hkL).symm
    have h4 : ∑ i ∈ Ico k p.parts.card, min (part p i) k = ∑ i ∈ Ico k p.parts.card, part p i :=
      sum_congr rfl fun i hi => min_eq_left ((small i (by have := mem_Ico.1 hi; omega)).trans hk.le)
    have h5 : ∑ i ∈ Ico d k, part p i ≤ (k - d) * d := by
      simpa using sum_le_card_nsmul (Ico d k) (part p) d fun i hi => small i (mem_Ico.1 hi).1
    have h6 : d * (d - 1) + 2 * ((k - d) * d) ≤ k * (k - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = d + 1 + m := ⟨k - d - 1, by omega⟩
      have : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp
      · obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
        have e1 : c + 1 + 1 + m - (c + 1) = m + 1 := by omega
        have e2 : c + 1 + 1 + m - 1 = c + 1 + m := by omega
        rw [e1, e2, Nat.add_sub_cancel]
        nlinarith
    rw [h4]
    omega
  · intro h i hi
    have hid := (hd i).2 hi
    exact (key (i + 1) (by omega) hid).2 (h (i + 1) (by omega) (by omega))

end

/-- For `n ≥ 1`, a partition of `2n` is connected graphical if and only if it has at most `n + 1` parts and satisfies the
inequalities of Erdős and Gallai. -/
theorem connGraphical_iff_erdosGallai {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (2 * n)) :
    ConnGraphical p ↔ p.parts.card ≤ n + 1 ∧ ErdosGallai p := by
  rw [← graphical_iff_erdosGallai p (even_two_mul n)]
  constructor
  · intro h
    have hg : Graphical p := h.imp fun _ => And.left
    exact ⟨(connGraphical_iff hn p hg).1 h, hg⟩
  · exact fun h => (connGraphical_iff hn p h.2).2 h.1

open Classical in
/-- The number of connected graphical partitions of `2n` is the number of partitions of `2n` into at most `n + 1` parts that
satisfy the inequalities of Erdős and Gallai. -/
theorem card_connGraphical {n : ℕ} (hn : 1 ≤ n) :
    ((univ : Finset (Nat.Partition (2 * n))).filter fun p => ConnGraphical p).card =
      (univ.filter fun p : Nat.Partition (2 * n) => p.parts.card ≤ n + 1 ∧ ErdosGallai p).card := by
  congr 1
  ext p
  simp [connGraphical_iff_erdosGallai hn p]

end ConnectedGraphicalPartitions
