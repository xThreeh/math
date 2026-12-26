/-
Copyright (c) 2026 Franco Ceballos Rastello. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franco Ceballos Rastello
-/
import ForciblyConnectedOrder.NearTight

/-!
# Graphical partitions as walks

Cut a partition along its Durfee square of side `D`. For `1 ≤ j ≤ D` let `m j` be the number of parts
equal to `j` below the square and `g j` the same number for the conjugate partition. Put
`ξ j = m j - g j`, `h j = min (m j) (g j)` and `V i = ∑ j, min i j * ξ j`. Then the size is
`D ^ 2 + ∑ j * |ξ j| + 2 * ∑ j * h j`, the partition is graphical exactly when `V i ≥ i` for every
`1 ≤ i ≤ D`, and nearly tight when moreover `V i ≤ i + 1` for some `i`.
So `A n` counts the pairs `(ξ, h)` (`A_eq_walks`), and `h` is free: it is a partition with parts at
most `D`, given by how many times each part appears. Indices start at 0 in the code.
-/

open Finset

namespace Forcibly

/-! ### A partition from its square and the two multiplicity vectors -/

/-- `∑ m j` over `j ≥ k`. -/
def tail {D : ℕ} (m : Fin D → ℕ) (k : ℕ) : ℕ := ∑ j : Fin D, if k ≤ j then m j else 0

theorem tail_anti {D : ℕ} (m : Fin D → ℕ) : Antitone (tail m) := by
  intro a b hab
  refine sum_le_sum fun j _ => ?_
  split_ifs <;> omega

theorem tail_eq {D : ℕ} (m : Fin D → ℕ) (j : Fin D) : tail m j = m j + tail m (j + 1) := by
  have : m j = ∑ x : Fin D, if x = j then m x else 0 := by simp
  unfold tail
  rw [this, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x = j
  · subst h; simp
  · have : (x : ℕ) ≠ j := fun e => h (Fin.ext e)
    split_ifs <;> omega

theorem tail_top {D : ℕ} (m : Fin D → ℕ) : tail m D = 0 :=
  sum_eq_zero fun j _ => if_neg (by omega)

theorem sum_tail {D : ℕ} (m : Fin D → ℕ) (i : ℕ) :
    ∑ k ∈ range i, tail m k = ∑ j : Fin D, min i (j + 1) * m j := by
  unfold tail
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  congr 1
  rw [show (range i).filter (fun k => k ≤ (j : ℕ)) = range (min i (j + 1)) by
    ext x; simp only [mem_filter, mem_range]; omega, card_range]

theorem lt_card_iff {M : ℕ → ℕ} (hM : Antitone M) {D k i : ℕ} (hk : k < D) :
    k < ((range D).filter fun x => i < D + M x).card ↔ i < D + M k := by
  constructor
  · intro h
    by_contra hc
    have : ((range D).filter fun x => i < D + M x) ⊆ range k := by
      intro x hx
      have h1 := (mem_filter.1 hx).2
      by_contra hxk
      have := hM (not_lt.1 fun hh => hxk (mem_range.2 hh))
      omega
    have := card_le_card this
    rw [card_range] at this
    omega
  · intro h
    have : range (k + 1) ⊆ (range D).filter fun x => i < D + M x := by
      intro x hx
      have h1 := mem_range.1 hx
      have := hM (Nat.lt_succ_iff.1 h1)
      exact mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩
    have := card_le_card this
    rw [card_range] at this
    omega

def fRow {D : ℕ} (m g : Fin D → ℕ) (i : ℕ) : ℕ :=
  if i < D then D + tail g i else ((range D).filter fun k => i < D + tail m k).card

theorem fRow_anti {D : ℕ} (m g : Fin D → ℕ) : Antitone (fRow m g) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have h1 : tail g (i + 1) ≤ tail g i := tail_anti g (by omega)
  have h2 : ((range D).filter fun k => i + 1 < D + tail m k).card ≤
      ((range D).filter fun k => i < D + tail m k).card :=
    card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, by have := (mem_filter.1 hx).2; omega⟩
  have h3 := card_filter_le (range D) fun k => i + 1 < D + tail m k
  rw [card_range] at h3
  unfold fRow
  split_ifs <;> omega

/-- The partition with Durfee side `D`, multiplicities `m` below the square and `g` to its right. -/
def glue {D : ℕ} (m g : Fin D → ℕ) : YoungDiagram := ofRows (fRow m g) (fRow_anti m g) (D + tail m 0)

section glue
variable {D : ℕ} (m g : Fin D → ℕ)

theorem rowLen_glue (i : ℕ) : (glue m g).rowLen i = fRow m g i := by
  refine rowLen_ofRows _ _ _ (fun i hi => ?_) i
  rw [fRow, if_neg (by omega), card_eq_zero, filter_eq_empty_iff]
  intro x _
  have := tail_anti m (Nat.zero_le x)
  omega

theorem rowLen_glue_lt {i : ℕ} (hi : i < D) : (glue m g).rowLen i = D + tail g i := by
  rw [rowLen_glue, fRow, if_pos hi]

theorem colLen_glue_lt {k : ℕ} (hk : k < D) : (glue m g).colLen k = D + tail m k := by
  have key : ∀ i, i < (glue m g).colLen k ↔ i < D + tail m k := by
    intro i
    rw [← row_col, rowLen_glue, fRow]
    split_ifs with hi
    · omega
    · exact lt_card_iff (tail_anti m) hk
  have a1 := key ((glue m g).colLen k)
  have a2 := key (D + tail m k)
  omega

theorem diag_glue (i : ℕ) : i < D ↔ (i, i) ∈ glue m g := by
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_glue, fRow]
  split_ifs with hi
  · omega
  · have := card_filter_le (range D) fun k => i < D + tail m k
    rw [card_range] at this
    omega

theorem slack_glue {i : ℕ} (hi : i < D) : slack (glue m g) i =
    ∑ j : Fin D, (min (i + 1) (j + 1) : ℕ) * ((m j : ℤ) - g j) - (i + 1) := by
  have h1 := sum_tail m (i + 1)
  have h2 := sum_tail g (i + 1)
  have h3 : slack (glue m g) i =
      ((∑ k ∈ range (i + 1), tail m k : ℕ) : ℤ) - (∑ k ∈ range (i + 1), tail g k : ℕ) - (i + 1) := by
    unfold slack
    rw [sum_congr rfl (g := fun k => ((tail m k : ℤ) - tail g k) - 1)]
    · rw [sum_sub_distrib, sum_sub_distrib]
      push_cast
      simp
    · intro k hk
      have := mem_range.1 hk
      rw [rowLen_glue_lt m g (by omega), colLen_glue_lt m g (by omega)]
      push_cast; ring
  rw [h3, h1, h2]
  simp only [mul_sub, sum_sub_distrib]
  push_cast
  ring

theorem card_glue : (glue m g).card = D ^ 2 + ∑ j : Fin D, ((j : ℕ) + 1) * (m j + g j) := by
  have h := card_durfee (diag_glue m g)
  have e : ∀ x : Fin D → ℕ, ∑ k ∈ range D, tail x k = ∑ j : Fin D, ((j : ℕ) + 1) * x j := by
    intro x
    rw [sum_tail]
    exact sum_congr rfl fun j _ => by rw [min_eq_right (by omega)]
  rw [sum_congr rfl fun k hk => rowLen_glue_lt m g (mem_range.1 hk),
    sum_congr rfl fun k hk => colLen_glue_lt m g (mem_range.1 hk), sum_add_distrib, sum_add_distrib,
    e, e, sum_const, card_range, smul_eq_mul] at h
  simp only [mul_add, sum_add_distrib] at h ⊢
  rw [pow_two]
  omega

end glue

theorem tail_inj {D : ℕ} {m m' : Fin D → ℕ} (h : ∀ k < D, tail m k = tail m' k) : m = m' := by
  funext j
  have h1 := tail_eq m j
  have h2 := tail_eq m' j
  have h3 : tail m (j + 1) = tail m' (j + 1) := by
    rcases Nat.lt_or_ge ((j : ℕ) + 1) D with h4 | h4
    · exact h _ h4
    · rw [show (j : ℕ) + 1 = D by omega, tail_top, tail_top]
  have := h j j.2
  omega

theorem tail_diff {D : ℕ} (L : ℕ → ℕ) (hL : Antitone L) (hD : L D = 0) (k : ℕ) (hk : k ≤ D) :
    tail (fun j : Fin D => L j - L (j + 1)) k = L k := by
  induction hk using Nat.decreasingInduction with
  | self => rw [tail_top, hD]
  | of_succ k hk ih =>
    have := tail_eq (fun j : Fin D => L j - L (j + 1)) ⟨k, hk⟩
    have h2 := hL (Nat.le_succ k)
    simp only at this
    rw [this, ih]
    simp only [Nat.succ_eq_add_one] at h2
    omega

/-- Every partition is glued from its square and two multiplicity vectors. -/
theorem exists_glue (μ : YoungDiagram) : ∃ (D : ℕ) (m g : Fin D → ℕ), glue m g = μ := by
  obtain ⟨D, hD⟩ := exists_durfee μ
  have hc : ∀ k ≤ D, tail (fun j : Fin D => (μ.colLen j - D) - (μ.colLen (j + 1) - D)) k =
      μ.colLen k - D :=
    tail_diff (fun k => μ.colLen k - D) (fun a b h => Nat.sub_le_sub_right (μ.colLen_anti a b h) D)
      (Nat.sub_eq_zero_of_le (col_le hD le_rfl))
  have hr : ∀ k ≤ D, tail (fun j : Fin D => (μ.rowLen j - D) - (μ.rowLen (j + 1) - D)) k =
      μ.rowLen k - D :=
    tail_diff (fun k => μ.rowLen k - D) (fun a b h => Nat.sub_le_sub_right (μ.rowLen_anti a b h) D)
      (Nat.sub_eq_zero_of_le (row_le hD le_rfl))
  refine ⟨D, fun j => (μ.colLen j - D) - (μ.colLen (j + 1) - D),
    fun j => (μ.rowLen j - D) - (μ.rowLen (j + 1) - D), ext_row fun i => ?_⟩
  rw [rowLen_glue, fRow]
  split_ifs with hi
  · rw [hr i hi.le]
    have := row_ge hD hi
    omega
  · have h1 := row_le hD le_rfl
    have h2 := μ.rowLen_anti D i (by omega)
    rw [show ((range D).filter fun k => i < D +
        tail (fun j : Fin D => (μ.colLen j - D) - (μ.colLen (j + 1) - D)) k) =
        range (μ.rowLen i) by
      ext k
      rw [mem_filter, mem_range, mem_range]
      constructor
      · rintro ⟨h3, h4⟩
        rw [hc k h3.le] at h4
        have := col_ge hD h3
        exact (row_col μ i k).2 (by omega)
      · intro h3
        refine ⟨by omega, ?_⟩
        rw [hc k (by omega)]
        have := (row_col μ i k).1 h3
        omega, card_range]

/-! ### The walk -/

/-- The walk `V`, at time `i + 1`. -/
def walk {D : ℕ} (ξ : Fin D → ℤ) (i : ℕ) : ℤ := ∑ j : Fin D, (min (i + 1) (j + 1) : ℕ) * ξ j

/-- A side `D`, steps `ξ` and free multiplicities `h`. -/
abbrev WalkData : Type := Σ D : ℕ, (Fin D → ℤ) × (Fin D → ℕ)

/-- `V i ≥ i` for `1 ≤ i ≤ D`. -/
def Above (t : WalkData) : Prop := ∀ i < t.1, (i : ℤ) + 1 ≤ walk t.2.1 i

/-- `V i ≤ i + 1` for some `1 ≤ i ≤ D`. -/
def Touches (t : WalkData) : Prop := ∃ i < t.1, walk t.2.1 i ≤ (i : ℤ) + 1 + 1

/-- `D ^ 2 + ∑ j |ξ j| + 2 ∑ j h j`. -/
def wsize (t : WalkData) : ℕ :=
  t.1 ^ 2 + ∑ j : Fin t.1, ((j : ℕ) + 1) * (t.2.1 j).natAbs + 2 * ∑ j : Fin t.1, ((j : ℕ) + 1) * t.2.2 j

/-- The partition of a walk. -/
def ofWalk (t : WalkData) : YoungDiagram :=
  glue (fun j => t.2.2 j + (t.2.1 j).toNat) (fun j => t.2.2 j + (-t.2.1 j).toNat)

theorem card_ofWalk (t : WalkData) : (ofWalk t).card = wsize t := by
  rw [ofWalk, card_glue, wsize, add_assoc, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have : t.2.2 j + (t.2.1 j).toNat + (t.2.2 j + (-t.2.1 j).toNat) =
      (t.2.1 j).natAbs + 2 * t.2.2 j := by omega
  rw [this]; ring

theorem diag_ofWalk (t : WalkData) (i : ℕ) : i < t.1 ↔ (i, i) ∈ ofWalk t := diag_glue _ _ i

/-- The slack is the distance from the walk to the line. -/
theorem slack_ofWalk (t : WalkData) {i : ℕ} (hi : i < t.1) :
    slack (ofWalk t) i = walk t.2.1 i - (i + 1) := by
  rw [ofWalk, slack_glue _ _ hi, walk]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  congr 1
  push_cast
  omega

theorem ofWalk_bijective : Function.Bijective ofWalk := by
  constructor
  · rintro ⟨D, ξ, h⟩ ⟨D', ξ', h'⟩ e
    obtain rfl : D = D' := by
      have h1 := diag_ofWalk ⟨D, ξ, h⟩
      have h2 := diag_ofWalk ⟨D', ξ', h'⟩
      rw [e] at h1
      have a := (h1 D).trans (h2 D).symm
      have b := (h1 D').trans (h2 D').symm
      simp only at a b
      omega
    have e' : glue (fun j => h j + (ξ j).toNat) (fun j => h j + (-ξ j).toNat) =
      glue (fun j => h' j + (ξ' j).toNat) (fun j => h' j + (-ξ' j).toNat) := e
    have hm : (fun j => h j + (ξ j).toNat) = fun j => h' j + (ξ' j).toNat := by
      refine tail_inj fun k hk => ?_
      have a := colLen_glue_lt (fun j => h j + (ξ j).toNat) (fun j => h j + (-ξ j).toNat) hk
      rw [e', colLen_glue_lt _ _ hk] at a
      exact (Nat.add_left_cancel a).symm
    have hg : (fun j => h j + (-ξ j).toNat) = fun j => h' j + (-ξ' j).toNat := by
      refine tail_inj fun k hk => ?_
      have a := rowLen_glue_lt (fun j => h j + (ξ j).toNat) (fun j => h j + (-ξ j).toNat) hk
      rw [e', rowLen_glue_lt _ _ hk] at a
      exact (Nat.add_left_cancel a).symm
    have h1 : ξ = ξ' := funext fun j => by
      have a := congrFun hm j
      have b := congrFun hg j
      omega
    have h2 : h = h' := funext fun j => by
      have a := congrFun hm j
      have b := congrFun hg j
      omega
    rw [h1, h2]
  · intro μ
    obtain ⟨D, m, g, rfl⟩ := exists_glue μ
    refine ⟨⟨D, fun j => (m j : ℤ) - g j, fun j => min (m j) (g j)⟩, ?_⟩
    have h1 : (fun j => min (m j) (g j) + ((m j : ℤ) - g j).toNat) = m := funext fun j => by omega
    have h2 : (fun j => min (m j) (g j) + (-((m j : ℤ) - g j)).toNat) = g := funext fun j => by omega
    change glue (fun j => min (m j) (g j) + ((m j : ℤ) - g j).toNat)
      (fun j => min (m j) (g j) + (-((m j : ℤ) - g j)).toNat) = _
    rw [h1, h2]

/-- Graphical: even size and the walk stays on or above the line. -/
theorem graphical_ofWalk (t : WalkData) : Graphical (ofWalk t) ↔ Even (wsize t) ∧ Above t := by
  have key : (∀ i, (i, i) ∈ ofWalk t → 0 ≤ slack (ofWalk t) i) ↔ Above t := by
    refine forall_congr' fun i => ?_
    rw [← diag_ofWalk]
    refine imp_congr_right fun hi => ?_
    rw [slack_ofWalk t hi]
    omega
  constructor
  · intro h
    refine ⟨?_, key.1 (slack_of_graphical h)⟩
    obtain ⟨G, hG⟩ := h
    classical
    rw [← card_ofWalk, card_eq_sum _ _ le_rfl, Finset.sum_range]
    have h1 := G.sum_degrees_eq_twice_card_edges
    rw [sum_congr rfl fun v _ => (hG v).symm, sum_congr rfl (g := fun v => G.degree v), h1]
    · exact even_two_mul _
    · intro v _
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
      rfl
  · rintro ⟨h1, h2⟩
    exact (nashWilliams _ ((card_ofWalk t).symm ▸ h1)).2 (key.2 h2)

/-- Nearly tight: the walk touches the line or the one above it. -/
theorem typeII_ofWalk (t : WalkData) : TypeII (ofWalk t) ↔ Touches t := by
  refine exists_congr fun i => ?_
  rw [← diag_ofWalk]
  refine and_congr_right fun hi => ?_
  rw [slack_ofWalk t hi]
  omega

open Classical in
/-- Counting graphical partitions with a property is counting walks with it. -/
theorem card_filter_walks (n : ℕ) (Q : YoungDiagram → Prop) : ((GP n).filter Q).card =
    Nat.card {t : WalkData // (wsize t = 2 * n ∧ Above t) ∧ Q (ofWalk t)} := by
  have e : Nat.card {t : WalkData // (wsize t = 2 * n ∧ Above t) ∧ Q (ofWalk t)} =
      Nat.card {μ // μ ∈ (GP n).filter Q} := by
    refine Nat.card_congr ((Equiv.ofBijective ofWalk ofWalk_bijective).subtypeEquiv fun t => ?_)
    rw [Equiv.ofBijective_apply, mem_filter, mem_GP, card_ofWalk, graphical_ofWalk]
    refine and_congr_left fun _ => and_congr_right fun h => ?_
    rw [h]
    exact (and_iff_right (even_two_mul n)).symm
  rw [e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The base formula: `A n` is the number of walks of size `2 n` on or above the line. -/
theorem A_eq_walks (n : ℕ) : A n = Nat.card {t : WalkData // wsize t = 2 * n ∧ Above t} := by
  classical
  have h := card_filter_walks n fun _ => True
  simp only [filter_true, and_true] at h
  exact h

open Classical in
/-- The nearly tight ones are the walks that touch the line or the one above it. -/
theorem card_typeII_eq_walks (n : ℕ) : ((GP n).filter TypeII).card =
    Nat.card {t : WalkData // (wsize t = 2 * n ∧ Above t) ∧ Touches t} := by
  rw [card_filter_walks]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun t => and_congr_right fun _ => typeII_ofWalk t)

/-- So the walks that touch are at most the forcibly connected partitions. -/
theorem touching_walks_le_F (n : ℕ) :
    Nat.card {t : WalkData // (wsize t = 2 * n ∧ Above t) ∧ Touches t} ≤ F n := by
  classical
  rw [← card_typeII_eq_walks]
  exact card_typeII_le n

end Forcibly
