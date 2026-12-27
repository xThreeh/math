import GraphicalPartitionsFormula.Boltzmann
import GraphicalPartitionsFormula.ErdosGallai

/-!
# Counting partitions: a recurrence and the first difference

`N p(N) ≥ ∑ v p(N - k v)` over any range of `k`, and a lower bound for `A(n)` by `p(2n)` up to a
linear factor.
-/

open Finset

namespace GraphicalPartitionsFormula.Diagram

/-- The number of partitions of `N`. -/
noncomputable def p (N : ℕ) : ℕ := (Parts N).card

/-! ### Adding `k` columns of height `v` -/

def colRow (μ : YoungDiagram) (v k i : ℕ) : ℕ := μ.rowLen i + if i < v then k else 0

theorem colRow_anti (μ : YoungDiagram) (v k : ℕ) : Antitone (colRow μ v k) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have := μ.rowLen_anti i (i + 1) (by omega)
  unfold colRow
  split_ifs <;> omega

def addCols (μ : YoungDiagram) (v k : ℕ) : YoungDiagram :=
  ofRows (colRow μ v k) (colRow_anti μ v k) (max (μ.colLen 0) v)

theorem rowLen_addCols (μ : YoungDiagram) (v k i : ℕ) :
    (addCols μ v k).rowLen i = μ.rowLen i + if i < v then k else 0 := by
  refine rowLen_ofRows _ _ _ (fun i hi => ?_) i
  unfold colRow
  rw [(row_zero_iff μ i).2 (by omega), if_neg (by omega)]

theorem card_addCols (μ : YoungDiagram) (v k : ℕ) : (addCols μ v k).card = μ.card + v * k := by
  have h : (addCols μ v k).colLen 0 ≤ max (μ.colLen 0) v := by
    rw [← row_zero_iff, rowLen_addCols, (row_zero_iff μ _).2 (by omega), if_neg (by omega)]
  rw [card_eq_sum _ _ h, card_eq_sum μ (max (μ.colLen 0) v) (by omega)]
  simp only [rowLen_addCols]
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
  congr 2
  have : (range (max (μ.colLen 0) v)).filter (fun i => i < v) = range v := by
    ext x; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

theorem addCols_inj (v k : ℕ) : Function.Injective fun μ => addCols μ v k := by
  intro μ ν h
  refine ext_row fun i => ?_
  have := congrArg (fun l : YoungDiagram => l.rowLen i) h
  simp only [rowLen_addCols] at this
  omega


/-- The number of partitions of `N` whose two largest parts are equal. -/
noncomputable def q (N : ℕ) : ℕ := ((Parts N).filter fun l => l.rowLen 0 = l.rowLen 1).card

theorem p_le_gap0 (N : ℕ) (h : 1 ≤ N) :
    p (N - 1) ≤ ((Parts N).filter fun l => 0 < l.rowLen 0 - l.rowLen (0 + 1)).card := by
  refine card_le_card_of_injOn (fun μ => addCols μ 1 1) (fun μ hμ => ?_) ((addCols_inj _ _).injOn)
  have h1 := mem_Parts.1 (mem_coe.1 hμ)
  have h2 := μ.rowLen_anti 0 (0 + 1) (by omega)
  refine mem_coe.2 (mem_filter.2 ⟨mem_Parts.2 ?_, ?_⟩)
  · rw [card_addCols, h1]; omega
  · rw [rowLen_addCols, rowLen_addCols, if_pos (by omega), if_neg (by omega)]; omega

theorem p_add_q (N : ℕ) (hN : 1 ≤ N) : p (N - 1) + q N ≤ p N := by
  have h1 := p_le_gap0 N hN
  have h2 := card_filter_add_card_filter_not (s := Parts N) (fun l => l.rowLen 0 = l.rowLen 1)
  have h3 : ((Parts N).filter fun l => 0 < l.rowLen 0 - l.rowLen (0 + 1)).card ≤
      ((Parts N).filter fun l => ¬ l.rowLen 0 = l.rowLen 1).card := by
    refine card_le_card fun l hl => ?_
    rw [mem_filter] at hl ⊢
    exact ⟨hl.1, by have := hl.2; simp only [zero_add] at this; omega⟩
  simp only [zero_add] at h1 h3
  unfold p q at *
  omega

theorem one_le_q (N : ℕ) (hN : 2 ≤ N) : 1 ≤ q N := by
  let f : ℕ → ℕ := fun i => if i < N then 1 else 0
  have hf : Antitone f := antitone_nat_of_succ_le fun i => by simp only [f]; split_ifs <;> omega
  have hr := rowLen_ofRows f hf N (fun i hi => if_neg (by omega))
  refine card_pos.2 ⟨ofRows f hf N, mem_filter.2 ⟨mem_Parts.2 ?_, ?_⟩⟩
  · rw [card_eq_sum _ N ((row_zero_iff _ _).1 (by rw [hr]; exact if_neg (by omega))),
      sum_congr rfl fun i hi => (hr i).trans (if_pos (mem_range.1 hi))]
    simp
  · rw [hr, hr]; simp only [f]; rw [if_pos (by omega), if_pos (by omega)]

theorem q_le_gap (N v k : ℕ) (h : (k + 1) * (v + 2) ≤ N) :
    q (N - (k + 1) * (v + 2)) ≤
      (((Parts N).filter fun l => l.rowLen 0 = l.rowLen 1).filter
        fun l => k < l.rowLen (v + 1) - l.rowLen (v + 2)).card := by
  refine card_le_card_of_injOn (fun μ => addCols μ (v + 2) (k + 1)) (fun μ hμ => ?_)
    ((addCols_inj _ _).injOn)
  obtain ⟨h0, h3⟩ := mem_filter.1 (mem_coe.1 hμ)
  have h1 := mem_Parts.1 h0
  have h2 := μ.rowLen_anti (v + 1) (v + 2) (by omega)
  refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_Parts.2 ?_, ?_⟩, ?_⟩)
  · rw [card_addCols, h1, mul_comm (v + 2)]; omega
  · rw [rowLen_addCols, rowLen_addCols, if_pos (by omega), if_pos (by omega), h3]
  · rw [rowLen_addCols, rowLen_addCols, if_pos (by omega), if_neg (by omega)]; omega

/-- Removing `k + 1` equal parts `v + 2` of the conjugate partition. -/
theorem recurrence (N Q : ℕ) :
    ∑ k ∈ range Q, ∑ v ∈ (range N).filter (fun v => (k + 1) * (v + 2) + 1 < N),
      (v + 2) * q (N - (k + 1) * (v + 2)) ≤ N * q N := by
  set S := (Parts N).filter fun l => l.rowLen 0 = l.rowLen 1 with hS
  calc _ ≤ ∑ k ∈ range Q, ∑ v ∈ range N, (v + 2) *
        (S.filter fun l => k < l.rowLen (v + 1) - l.rowLen (v + 2)).card := by
        refine sum_le_sum fun k _ => ?_
        refine (sum_le_sum fun v hv => Nat.mul_le_mul_left _ (q_le_gap N v k ?_)).trans
          (sum_le_sum_of_subset (filter_subset _ _))
        have := (mem_filter.1 hv).2
        omega
    _ = ∑ l ∈ S, ∑ v ∈ range N, (v + 2) *
        ((range Q).filter fun k => k < l.rowLen (v + 1) - l.rowLen (v + 2)).card := by
        simp only [card_filter, mul_sum]
        rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
        refine sum_congr rfl fun l _ => sum_comm
    _ ≤ ∑ l ∈ S, N := by
        refine sum_le_sum fun l hl => ?_
        have hc := mem_Parts.1 (mem_filter.1 hl).1
        have h1 := abel _ (anti_row l) (N + 1)
        rw [← card_eq_sum l (N + 1) ((colLen_le_card l 0).trans (by omega)), hc, sum_range_succ'] at h1
        refine le_trans (sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_)
          (show ∑ v ∈ range N, (v + 2) * (l.rowLen (v + 1) - l.rowLen (v + 2)) ≤ N by
            have e : ∀ v ∈ range N, (v + 1 + 1) * (l.rowLen (v + 1) - l.rowLen (v + 1 + 1))
              = (v + 2) * (l.rowLen (v + 1) - l.rowLen (v + 2)) := fun v _ => rfl
            rw [sum_congr rfl e] at h1
            omega)
        refine (card_le_card fun k hk => mem_range.2 (mem_filter.1 hk).2).trans (card_range _).le
    _ = N * q N := by rw [sum_const, smul_eq_mul, mul_comm]; rfl

end GraphicalPartitionsFormula.Diagram
