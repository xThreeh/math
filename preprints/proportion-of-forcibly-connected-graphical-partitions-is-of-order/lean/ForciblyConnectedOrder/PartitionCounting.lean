import ForciblyConnectedOrder.Boltzmann
import ForciblyConnectedOrder.ErdosGallai

/-!
# Counting partitions: a recurrence and the first difference

`N p(N) ≥ ∑ v p(N - k v)` over any range of `k`, and a lower bound for `A(n)` by `p(2n)` up to a
linear factor.
-/

open Finset

namespace Forcibly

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

theorem p_le_gap (N v k : ℕ) (h : (k + 1) * (v + 1) ≤ N) :
    p (N - (k + 1) * (v + 1)) ≤
      ((Parts N).filter fun l => k < l.rowLen v - l.rowLen (v + 1)).card := by
  refine card_le_card_of_injOn (fun μ => addCols μ (v + 1) (k + 1)) (fun μ hμ => ?_)
    ((addCols_inj _ _).injOn)
  have h1 := mem_Parts.1 (mem_coe.1 hμ)
  have h2 := μ.rowLen_anti v (v + 1) (by omega)
  refine mem_coe.2 (mem_filter.2 ⟨mem_Parts.2 ?_, ?_⟩)
  · rw [card_addCols, h1, mul_comm (v + 1)]; omega
  · rw [rowLen_addCols, rowLen_addCols, if_pos (by omega), if_neg (by omega)]; omega

theorem recurrence (N Q : ℕ) :
    ∑ k ∈ range Q, ∑ v ∈ (range N).filter (fun v => (k + 1) * (v + 1) < N),
      (v + 1) * p (N - (k + 1) * (v + 1)) ≤ N * p N := by
  calc _ ≤ ∑ k ∈ range Q, ∑ v ∈ range N, (v + 1) *
        ((Parts N).filter fun l => k < l.rowLen v - l.rowLen (v + 1)).card := by
        refine sum_le_sum fun k _ => ?_
        refine (sum_le_sum fun v hv => Nat.mul_le_mul_left _ (p_le_gap N v k ?_)).trans
          (sum_le_sum_of_subset (filter_subset _ _))
        exact (mem_filter.1 hv).2.le
    _ = ∑ l ∈ Parts N, ∑ v ∈ range N, (v + 1) *
        ((range Q).filter fun k => k < l.rowLen v - l.rowLen (v + 1)).card := by
        simp only [card_filter, mul_sum]
        rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
        refine sum_congr rfl fun l _ => sum_comm
    _ ≤ ∑ l ∈ Parts N, N := by
        refine sum_le_sum fun l hl => ?_
        have h1 := abel _ (anti_row l) N
        rw [← card_eq_sum l N ((colLen_le_card l 0).trans (mem_Parts.1 hl).le), mem_Parts.1 hl] at h1
        refine le_trans (sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_) (Nat.le.intro h1.symm)
        refine (card_le_card fun k hk => mem_range.2 (mem_filter.1 hk).2).trans (card_range _).le
    _ = N * p N := by rw [sum_const, smul_eq_mul, mul_comm]; rfl

/-! ### The first difference -/

/-- The number of partitions of `N` whose two largest parts are equal. -/
noncomputable def q (N : ℕ) : ℕ := ((Parts N).filter fun l => l.rowLen 0 = l.rowLen 1).card

theorem p_add_q (N : ℕ) (hN : 1 ≤ N) : p (N - 1) + q N ≤ p N := by
  have h1 := p_le_gap N 0 0 (by omega)
  have h2 := card_filter_add_card_filter_not (s := Parts N) (fun l => l.rowLen 0 = l.rowLen 1)
  have h3 : ((Parts N).filter fun l => 0 < l.rowLen 0 - l.rowLen (0 + 1)).card ≤
      ((Parts N).filter fun l => ¬ l.rowLen 0 = l.rowLen 1).card := by
    refine card_le_card fun l hl => ?_
    rw [mem_filter] at hl ⊢
    exact ⟨hl.1, by have := hl.2; simp only [zero_add] at this; omega⟩
  simp only [zero_add, one_mul] at h1 h3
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

/-- Take the excess of the largest part and spread it as parts equal to 1. -/
theorem p_le_q (N : ℕ) (hN : 2 ≤ N) : p N ≤ (N + 2) * q N := by
  classical
  have h1 : ((Parts N).filter fun l => l.rowLen 1 = 0).card ≤ 1 := by
    refine card_le_one.2 fun l hl l' hl' => ?_
    rw [mem_filter, mem_Parts] at hl hl'
    have key : ∀ l : YoungDiagram, l.card = N → l.rowLen 1 = 0 →
        ∀ i, l.rowLen i = if i = 0 then N else 0 := by
      intro l h1 h2 i
      have h3 := card_eq_sum l 1 ((row_zero_iff l 1).1 h2)
      rw [sum_range_one, h1] at h3
      split_ifs with hi
      · rw [hi, h3]
      · have := l.rowLen_anti 1 i (by omega); omega
    exact ext_row fun i => by rw [key l hl.1 hl.2, key l' hl'.1 hl'.2]
  have h2 : ((Parts N).filter fun l => ¬ l.rowLen 1 = 0).card ≤ (N + 1) * q N := by
    rw [q, ← card_range (N + 1), ← card_product]
    have leg : ∀ l : YoungDiagram, l.rowLen (0 + 1) + (l.rowLen 0 - l.rowLen 1) ≤ l.rowLen 0 := by
      intro l
      have := l.rowLen_anti 0 1 (by omega)
      rw [zero_add]; omega
    have leg' : ∀ l : YoungDiagram, ¬ l.rowLen 1 = 0 → 0 < l.colLen 0 →
        l.rowLen 0 - l.rowLen 1 < l.rowLen 0 := by
      intro l h _
      have := l.rowLen_anti 0 1 (by omega)
      omega
    refine card_le_card_of_injOn
      (fun l => (l.rowLen 0 - l.rowLen 1, op l 0 (l.rowLen 0 - l.rowLen 1) (l.rowLen 0 - l.rowLen 1)))
      (fun l hl => ?_) (fun l hl l' hl' h => ?_)
    · obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hl)
      have c := row_col l 0 0
      have c1 := row_col l 1 0
      have e := l.rowLen_anti 0 1 (by omega)
      refine mem_coe.2 (mem_product.2 ⟨mem_range.2 ?_, mem_filter.2 ⟨mem_Parts.2 ?_, ?_⟩⟩)
      · have := rowLen_le_card l 0
        rw [mem_Parts.1 a] at this
        simp only; omega
      · simp only
        have := card_op l 0 _ (l.rowLen 0 - l.rowLen 1) (leg l) (leg' l b) (Or.inl (by omega))
        rw [mem_Parts.1 a] at this
        omega
      · simp only
        rw [rowLen_op l _ _ _ (leg l) (leg' l b), rowLen_op l _ _ _ (leg l) (leg' l b)]
        unfold opRow
        rw [if_pos (by omega), if_pos rfl, if_pos (by omega), if_neg (by omega)]
        omega
    · obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hl)
      obtain ⟨a', b'⟩ := mem_filter.1 (mem_coe.1 hl')
      simp only [Prod.mk.injEq] at h
      obtain ⟨hm, h⟩ := h
      have r1 := rowLen_op l _ _ (l.rowLen 0 - l.rowLen 1) (leg l) (leg' l b)
      have r2 := rowLen_op l' _ _ (l'.rowLen 0 - l'.rowLen 1) (leg l') (leg' l' b')
      have c1 := colLen_zero_op l _ _ (l.rowLen 0 - l.rowLen 1) (leg l) (leg' l b)
      have c2 := colLen_zero_op l' _ _ (l'.rowLen 0 - l'.rowLen 1) (leg l') (leg' l' b')
      rw [h] at r1 c1
      have hc : l.colLen 0 = l'.colLen 0 := by omega
      have e := l.rowLen_anti 0 1 (by omega)
      have e' := l'.rowLen_anti 0 1 (by omega)
      have hrow : ∀ i, l.rowLen i = l'.rowLen i := by
        intro i
        have z := row_zero_iff l i
        have z' := row_zero_iff l' i
        have t1 := r1 i
        have t2 := r2 i
        have s1 := r1 1
        have s2 := r2 1
        have z1 := row_zero_iff l 1
        have z1' := row_zero_iff l' 1
        unfold opRow at t1 t2 s1 s2
        rw [if_pos (by omega), if_neg (by omega)] at s1 s2
        by_cases hi : i < l.colLen 0
        · rw [if_pos (by omega)] at t1 t2
          by_cases h0 : i = 0
          · subst h0; omega
          · rw [if_neg h0] at t1 t2; omega
        · omega
      exact ext_row hrow
  have h3 := card_filter_add_card_filter_not (s := Parts N) (fun l => l.rowLen 1 = 0)
  have h4 := one_le_q N hN
  have : (N + 2) * q N = (N + 1) * q N + q N := by ring
  unfold p
  omega

/-- `A(n)` is at least `p(2n) / (2n + 2)`. -/
theorem p_le_A (n : ℕ) (hn : 1 ≤ n) : p (2 * n) ≤ (2 * n + 2) * A n := by
  have h1 := p_add_q (2 * n) (by omega)
  have h2 : p (2 * n) ≤ A n + p (2 * n - 1) := erdosRichmond_card n
  exact (p_le_q (2 * n) (by omega)).trans (Nat.mul_le_mul_left _ (by omega))

theorem one_le_p (N : ℕ) : 1 ≤ p N := by
  rcases Nat.lt_or_ge N 2 with h | h
  · refine card_pos.2 ⟨addCols ⊥ 1 N, mem_Parts.2 ?_⟩
    rw [card_addCols]; simp
  · have := one_le_q N h
    have := p_add_q N (by omega)
    omega

end Forcibly
