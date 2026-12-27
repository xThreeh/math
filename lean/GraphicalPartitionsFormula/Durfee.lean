import GraphicalPartitionsFormula.ErdosGallai
import GraphicalPartitionsFormula.Pairs

/-!
# The Durfee square and the column lists of Kohnert

A partition with Durfee square `d` is the square, the columns to its right (a list `e'` with parts at most `d`) and
the rows below it (a list `c` with parts at most `d`). The inequalities of Nash-Williams, which decide if it is
graphical, say that `Cond c (d :: e')`: from every column on, `d :: e'` has at most as many cells as `c`
(`ok_build`). So the graphical partitions of `2n` are counted by `Pairs.Pf` (`A_eq`).
-/

open Finset

set_option linter.unusedSimpArgs false

namespace GraphicalPartitionsFormula.Durfee

/-! ### Majorization -/

/-- The prefix sums of `f` stay below those of `g` if and only if the parts above `s` do, for every `s`. -/
theorem prefix_iff_tails {f g : ℕ → ℕ} (hf : Antitone f) (hg : Antitone g) (d : ℕ) :
    (∀ j ≤ d, ∑ k ∈ range j, f k ≤ ∑ k ∈ range j, g k) ↔
      ∀ s, ∑ k ∈ range d, (f k - s) ≤ ∑ k ∈ range d, (g k - s) := by
  constructor
  · intro h s
    -- the indices with `f k > s` are the first `J`
    obtain ⟨J, hJd, hJ⟩ : ∃ J ≤ d, ∀ k < d, (s < f k ↔ k < J) := by
      classical
      by_cases hall : ∀ k < d, s < f k
      · exact ⟨d, le_rfl, fun k hk => ⟨fun _ => hk, fun _ => hall k hk⟩⟩
      · push_neg at hall
        let J := Nat.find hall
        have hJ1 : J < d ∧ f J ≤ s := Nat.find_spec hall
        refine ⟨J, hJ1.1.le, fun k hk => ⟨fun hs => ?_, fun hkJ => ?_⟩⟩
        · by_contra hc
          have := hf (show J ≤ k by omega)
          omega
        · have := Nat.find_min hall hkJ
          push_neg at this
          exact this (by omega)
    have e1 : ∑ k ∈ range d, (f k - s) = ∑ k ∈ range J, (f k - s) := by
      rw [← sum_range_add_sum_Ico _ hJd]
      have : ∑ k ∈ Ico J d, (f k - s) = 0 := sum_eq_zero fun k hk => by
        obtain ⟨h1, h2⟩ := mem_Ico.1 hk
        have := (hJ k h2).not.2 (by omega)
        omega
      rw [this, add_zero]
    have e2 : ∑ k ∈ range J, (f k - s) + J * s = ∑ k ∈ range J, f k := by
      rw [show J * s = ∑ _k ∈ range J, s by simp, ← sum_add_distrib]
      exact sum_congr rfl fun k hk => by
        have := (hJ k (by have := mem_range.1 hk; omega)).2 (mem_range.1 hk)
        omega
    have e3 : ∑ k ∈ range J, g k ≤ ∑ k ∈ range J, (g k - s) + J * s := by
      rw [show J * s = ∑ _k ∈ range J, s by simp, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by omega
    have e4 : ∑ k ∈ range J, (g k - s) ≤ ∑ k ∈ range d, (g k - s) :=
      sum_le_sum_of_subset (range_subset_range.2 hJd)
    have := h J hJd
    omega
  · intro h j hj
    cases j with
    | zero => simp
    | succ j =>
    set s := g j
    have e1 : ∑ k ∈ range (j + 1), f k ≤ ∑ k ∈ range (j + 1), (f k - s) + (j + 1) * s := by
      rw [show (j + 1) * s = ∑ _k ∈ range (j + 1), s by simp, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by omega
    have e2 : ∑ k ∈ range (j + 1), (f k - s) ≤ ∑ k ∈ range d, (f k - s) :=
      sum_le_sum_of_subset (range_subset_range.2 hj)
    have e3 : ∑ k ∈ range d, (g k - s) = ∑ k ∈ range (j + 1), (g k - s) := by
      rw [← sum_range_add_sum_Ico _ hj]
      have : ∑ k ∈ Ico (j + 1) d, (g k - s) = 0 := sum_eq_zero fun k hk => by
        have := hg (show j ≤ k by have := (mem_Ico.1 hk).1; omega)
        omega
      rw [this, add_zero]
    have e4 : ∑ k ∈ range (j + 1), (g k - s) + (j + 1) * s = ∑ k ∈ range (j + 1), g k := by
      rw [show (j + 1) * s = ∑ _k ∈ range (j + 1), s by simp, ← sum_add_distrib]
      exact sum_congr rfl fun k hk => by
        have := hg (show k ≤ j by have := mem_range.1 hk; omega)
        omega
    have := h s
    omega

/-! ### Counting the parts above a level -/

/-- Number of parts above `k`. -/
def above (x : List ℕ) (k : ℕ) : ℕ := x.countP (k < ·)

theorem above_anti (x : List ℕ) : Antitone (above x) := by
  intro a b hab
  unfold above
  exact List.countP_mono_left fun y _ h => by simp only [decide_eq_true_eq] at h ⊢; omega

theorem sum_above (x : List ℕ) (j : ℕ) : ∑ k ∈ range j, above x k = (x.map (min · j)).sum := by
  induction x with
  | nil => simp [above]
  | cons a x ih =>
    simp only [above, List.countP_cons, decide_eq_true_eq, List.map_cons, List.sum_cons] at ih ⊢
    rw [sum_add_distrib, ih, add_comm]
    congr 1
    rw [← card_filter, show (range j).filter (· < a) = range (min a j) by ext; simp; omega, card_range]

theorem sum_min_eq (x : List ℕ) {d : ℕ} (h : ∀ y ∈ x, y ≤ d) : (x.map (min · d)).sum = x.sum := by
  rw [List.map_congr_left (g := id) fun y hy => by simp [min_eq_left (h y hy)], List.map_id]

theorem above_drop {x : List ℕ} (hx : x.Pairwise (· ≥ ·)) (k s : ℕ) :
    above (x.drop s) k = above x k - s := by
  induction x generalizing s with
  | nil => simp [above]
  | cons a x ih =>
    cases s with
    | zero => simp
    | succ s =>
      rw [List.drop_succ_cons, ih hx.of_cons]
      simp only [above, List.countP_cons, decide_eq_true_eq]
      split_ifs with ha
      · omega
      · have : x.countP (k < ·) = 0 := List.countP_eq_zero.2 fun y hy h => by
          have := List.rel_of_pairwise_cons hx hy
          simp only [decide_eq_true_eq] at h
          omega
        omega

theorem sum_above_sub {x : List ℕ} (hx : x.Pairwise (· ≥ ·)) {d : ℕ} (h : ∀ y ∈ x, y ≤ d) (s : ℕ) :
    ∑ k ∈ range d, (above x k - s) = (x.drop s).sum := by
  simp_rw [← above_drop hx]
  rw [sum_above, sum_min_eq _ fun y hy => h y (List.mem_of_mem_drop hy)]

/-- The prefix form and the tail form of the condition, for lists with parts at most `d`. -/
theorem prefix_iff_cond {c e : List ℕ} (hc : c.Pairwise (· ≥ ·)) (he : e.Pairwise (· ≥ ·)) {d : ℕ}
    (hcd : ∀ y ∈ c, y ≤ d) (hed : ∀ y ∈ e, y ≤ d) :
    (∀ j ≤ d, ∑ k ∈ range j, above e k ≤ ∑ k ∈ range j, above c k) ↔ Pairs.Cond c e := by
  rw [prefix_iff_tails (above_anti e) (above_anti c) d, Pairs.Cond]
  simp_rw [sum_above_sub he hed, sum_above_sub hc hcd]

end GraphicalPartitionsFormula.Durfee
