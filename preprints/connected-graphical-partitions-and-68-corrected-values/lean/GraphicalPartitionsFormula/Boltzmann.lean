import GraphicalPartitionsFormula.Diagrams

/-!
# Counting partitions with small gaps and with a small Durfee square

The Boltzmann bound of the note, written with finite sums only.
-/

open Finset

namespace GraphicalPartitionsFormula.Diagram

theorem abel (f : ℕ → ℕ) (hf : Antitone f) (M : ℕ) :
    ∑ i ∈ range M, f i = ∑ i ∈ range M, (i + 1) * (f i - f (i + 1)) + M * f M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (hf (Nat.le_succ M))
    simp only [Nat.succ_eq_add_one] at hc
    rw [hc, Nat.add_sub_cancel_left]
    ring

theorem gap_sum (f : ℕ → ℕ) (hf : Antitone f) (M : ℕ) :
    ∑ i ∈ range M, (f i - f (i + 1)) + f M = f 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have := hf (Nat.le_succ M)
    simp only [Nat.succ_eq_add_one] at this
    omega

theorem rowLen_le_card (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.card := by
  rw [YoungDiagram.rowLen_eq_card]
  exact card_le_card (filter_subset _ _)

theorem colLen_le_card (μ : YoungDiagram) (i : ℕ) : μ.colLen i ≤ μ.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact card_le_card (filter_subset _ _)

theorem anti_row (μ : YoungDiagram) : Antitone μ.rowLen := fun i j h => μ.rowLen_anti i j h

theorem row_card_zero (μ : YoungDiagram) : μ.rowLen μ.card = 0 :=
  (row_zero_iff μ _).2 (colLen_le_card μ 0)

/-- The exponent given to the gap with index `i`. -/
def ex (J i : ℕ) : ℕ := i + 1 + if i < J then J else 0

theorem ex_sum (μ : YoungDiagram) (J : ℕ) (hJ : J ≤ μ.card) :
    ∑ i ∈ range μ.card, ex J i * (μ.rowLen i - μ.rowLen (i + 1))
      = μ.card + J * (μ.rowLen 0 - μ.rowLen J) := by
  have h1 := abel _ (anti_row μ) μ.card
  rw [← card_eq_sum μ μ.card (colLen_le_card μ 0), row_card_zero, mul_zero, add_zero] at h1
  have h2 := gap_sum _ (anti_row μ) J
  have h3 : ∑ i ∈ range μ.card, (if i < J then J else 0) * (μ.rowLen i - μ.rowLen (i + 1))
      = J * ∑ i ∈ range J, (μ.rowLen i - μ.rowLen (i + 1)) := by
    rw [mul_sum, ← sum_subset (range_subset_range.2 hJ)]
    · exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.1 hi)]
    · intro i _ hi
      rw [if_neg (fun h => hi (mem_range.2 h)), zero_mul]
  simp only [ex, add_mul _ (ite _ _ _), sum_add_distrib]
  rw [h3, ← h1, ← h2, Nat.add_sub_cancel]

theorem gaps_inj {N : ℕ} {l l' : YoungDiagram} (hl : l.card = N) (hl' : l'.card = N)
    (h : ∀ i < N, l.rowLen i - l.rowLen (i + 1) = l'.rowLen i - l'.rowLen (i + 1)) : l = l' := by
  have z : l.rowLen N = 0 := hl ▸ row_card_zero l
  have z' : l'.rowLen N = 0 := hl' ▸ row_card_zero l'
  refine ext_row fun i => ?_
  rcases le_total N i with hi | hi
  · have := anti_row l hi
    have := anti_row l' hi
    omega
  · have key : ∀ k ≤ N, l.rowLen (N - k) = l'.rowLen (N - k) := by
      intro k
      induction k with
      | zero => intro _; simp [z, z']
      | succ k ih =>
        intro hk
        have e := ih (by omega)
        have e2 := h (N - (k + 1)) (by omega)
        have e3 : N - (k + 1) + 1 = N - k := by omega
        rw [e3] at e2
        have := anti_row l (show N - (k + 1) ≤ N - k by omega)
        have := anti_row l' (show N - (k + 1) ≤ N - k by omega)
        omega
    have := key (N - i) (by omega)
    rwa [Nat.sub_sub_self hi] at this

theorem geom_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (n : ℕ) :
    ∑ r ∈ range n, y ^ r ≤ 1 / (1 - y) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  have := pow_nonneg h0 n
  linarith

/-- The generating function bounds the number of partitions of the numbers up to `n`. -/
theorem count_le (n : ℕ) (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    ((∑ m ∈ range (n + 1), (Parts m).card : ℕ) : ℝ) * x ^ n ≤ ∏ i ∈ range n, 1 / (1 - x ^ (i + 1)) := by
  classical
  set S := (range (n + 1)).biUnion Parts with hS
  have hScard : S.card = ∑ m ∈ range (n + 1), (Parts m).card := by
    refine card_biUnion fun a _ b _ hab => disjoint_left.2 fun l h h' => hab ?_
    rw [← mem_Parts.1 h, mem_Parts.1 h']
  let φ : YoungDiagram → (Fin n → ℕ) := fun l i => l.rowLen i - l.rowLen (i + 1)
  let w : (Fin n → ℕ) → ℝ := fun f => ∏ i : Fin n, (x ^ ((i : ℕ) + 1)) ^ f i
  have hcard : ∀ l ∈ S, l.card ≤ n := by
    intro l hl
    obtain ⟨m, hm, h⟩ := mem_biUnion.1 hl
    rw [mem_Parts.1 h]; have := mem_range.1 hm; omega
  have total : ∀ l ∈ S, ∑ i ∈ range n, (i + 1) * (l.rowLen i - l.rowLen (i + 1)) = l.card := by
    intro l hl
    have hc := hcard l hl
    have h1 := abel _ (anti_row l) n
    rw [← card_eq_sum l n ((colLen_le_card l 0).trans hc),
      (row_zero_iff l n).2 ((colLen_le_card l 0).trans hc), mul_zero, add_zero] at h1
    exact h1.symm
  have step1 : ∀ l ∈ S, x ^ n ≤ w (φ l) := by
    intro l hl
    have e : w (φ l) = x ^ l.card := by
      rw [← total l hl, ← prod_pow_eq_pow_sum, ← Fin.prod_univ_eq_prod_range
        (fun i => x ^ ((i + 1) * (l.rowLen i - l.rowLen (i + 1)))) n]
      exact prod_congr rfl fun i _ => (pow_mul _ _ _).symm
    rw [e]
    exact pow_le_pow_of_le_one h0.le h1.le (hcard l hl)
  have hinj : Set.InjOn φ S := by
    intro l hl l' hl' h
    have h2 : ∀ i < n, l.rowLen i - l.rowLen (i + 1) = l'.rowLen i - l'.rowLen (i + 1) :=
      fun i hi => congrFun h ⟨i, hi⟩
    have h3 : l'.card = l.card := by
      rw [← total l hl, ← total l' hl']
      exact sum_congr rfl fun i hi => by rw [h2 i (mem_range.1 hi)]
    exact gaps_inj rfl h3 fun i hi => h2 i (hi.trans_le (hcard l hl))
  have hw : ∀ f, 0 ≤ w f := fun f => prod_nonneg fun i _ => pow_nonneg (pow_nonneg h0.le _) _
  rw [← hScard]
  calc (S.card : ℝ) * x ^ n = ∑ _l ∈ S, x ^ n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ S, w (φ l) := sum_le_sum step1
    _ = ∑ f ∈ S.image φ, w f := (sum_image hinj).symm
    _ ≤ ∑ f ∈ Fintype.piFinset fun _ : Fin n => range (n + 1), w f := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun f _ _ => hw f
        intro f hf
        obtain ⟨l, hl, rfl⟩ := mem_image.1 hf
        refine Fintype.mem_piFinset.2 fun i => mem_range.2 ?_
        have a := rowLen_le_card l i
        have b := hcard l hl
        change l.rowLen i - l.rowLen (i + 1) < n + 1
        omega
    _ = ∏ i : Fin n, ∑ r ∈ range (n + 1), (x ^ ((i : ℕ) + 1)) ^ r := (prod_univ_sum _ _).symm
    _ ≤ ∏ i : Fin n, 1 / (1 - x ^ ((i : ℕ) + 1)) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun r _ => pow_nonneg (pow_nonneg h0.le _) _)
          fun i _ => geom_le (pow_nonneg h0.le _) (pow_lt_one₀ h0.le h1 ?_) _
        omega
    _ = _ := Fin.prod_univ_eq_prod_range (fun i => 1 / (1 - x ^ (i + 1))) n

end GraphicalPartitionsFormula.Diagram
