import ForciblyConnectedOrder.Combinatorics

/-!
# Counting partitions with small gaps and with a small Durfee square

The Boltzmann bound of the note, written with finite sums only.
-/

open Finset

namespace Forcibly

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

/-- Lemma 4 together with the Markov step of Lemma 5, for the set of partitions of `N`
with `λ_1 - λ_{J+1} ≤ g`. -/
theorem gap_count (N J g : ℕ) (hJ : J ≤ N) (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (((Parts N).filter fun l => l.rowLen 0 - l.rowLen J ≤ g).card : ℝ) * (x ^ N * x ^ (J * g))
      ≤ ∏ i ∈ range N, 1 / (1 - x ^ ex J i) := by
  classical
  set S := (Parts N).filter fun l => l.rowLen 0 - l.rowLen J ≤ g with hS
  let φ : YoungDiagram → (Fin N → ℕ) := fun l i => l.rowLen i - l.rowLen (i + 1)
  let w : (Fin N → ℕ) → ℝ := fun f => ∏ i : Fin N, (x ^ ex J i) ^ f i
  have hcard : ∀ l ∈ S, l.card = N := fun l hl => mem_Parts.1 (mem_filter.1 hl).1
  have step1 : ∀ l ∈ S, x ^ N * x ^ (J * g) ≤ w (φ l) := by
    intro l hl
    have hc := hcard l hl
    have hg := (mem_filter.1 hl).2
    have e : w (φ l) = x ^ (N + J * (l.rowLen 0 - l.rowLen J)) := by
      have := ex_sum l J (by omega)
      rw [hc] at this
      rw [← this, ← prod_pow_eq_pow_sum, ← Fin.prod_univ_eq_prod_range
        (fun i => x ^ (ex J i * (l.rowLen i - l.rowLen (i + 1)))) N]
      exact prod_congr rfl fun i _ => (pow_mul _ _ _).symm
    rw [e, ← pow_add]
    exact pow_le_pow_of_le_one h0.le h1.le (Nat.add_le_add_left (Nat.mul_le_mul_left _ hg) _)
  have hinj : Set.InjOn φ S := by
    intro l hl l' hl' h
    exact gaps_inj (hcard l hl) (hcard l' hl') fun i hi => congrFun h ⟨i, hi⟩
  have hw : ∀ f, 0 ≤ w f := fun f => prod_nonneg fun i _ => pow_nonneg (pow_nonneg h0.le _) _
  calc (S.card : ℝ) * (x ^ N * x ^ (J * g)) = ∑ _l ∈ S, x ^ N * x ^ (J * g) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ S, w (φ l) := sum_le_sum step1
    _ = ∑ f ∈ S.image φ, w f := (sum_image hinj).symm
    _ ≤ ∑ f ∈ Fintype.piFinset fun _ : Fin N => range (N + 1), w f := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun f _ _ => hw f
        intro f hf
        obtain ⟨l, hl, rfl⟩ := mem_image.1 hf
        refine Fintype.mem_piFinset.2 fun i => mem_range.2 ?_
        have a := rowLen_le_card l i
        have b := hcard l hl
        change l.rowLen i - l.rowLen (i + 1) < N + 1
        omega
    _ = ∏ i : Fin N, ∑ r ∈ range (N + 1), (x ^ ex J i) ^ r := (prod_univ_sum _ _).symm
    _ ≤ ∏ i : Fin N, 1 / (1 - x ^ ex J i) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun r _ => pow_nonneg (pow_nonneg h0.le _) _)
          fun i _ => geom_le (pow_nonneg h0.le _) (pow_lt_one₀ h0.le h1 ?_) _
        unfold ex; omega
    _ = _ := Fin.prod_univ_eq_prod_range (fun i => 1 / (1 - x ^ ex J i)) N

/-- At most `(N+1)^(2J)` partitions of `N` have a Durfee square of side at most `J`. -/
theorem durfee_count (N J : ℕ) :
    ((Parts N).filter fun l => (J, J) ∉ l).card ≤ (N + 1) ^ (2 * J) := by
  classical
  let φ : YoungDiagram → (Fin J → Fin (N + 1)) × (Fin J → Fin (N + 1)) := fun l =>
    (fun i => Fin.ofNat (N + 1) (l.rowLen i), fun i => Fin.ofNat (N + 1) (l.colLen i))
  have hc : (univ : Finset ((Fin J → Fin (N + 1)) × (Fin J → Fin (N + 1)))).card
      = (N + 1) ^ (2 * J) := by
    simp [two_mul, pow_add]
  rw [← hc]
  refine card_le_card_of_injOn φ (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro l hl l' hl' h
  obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hl)
  obtain ⟨h1', h2'⟩ := mem_filter.1 (mem_coe.1 hl')
  have c := mem_Parts.1 h1
  have c' := mem_Parts.1 h1'
  have hr : ∀ i < J, l.rowLen i = l'.rowLen i := by
    intro i hi
    have := congrArg Fin.val (congrFun (congrArg Prod.fst h) ⟨i, hi⟩)
    have a := rowLen_le_card l i
    have a' := rowLen_le_card l' i
    simp only [φ, Fin.val_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have hk : ∀ i < J, l.colLen i = l'.colLen i := by
    intro i hi
    have := congrArg Fin.val (congrFun (congrArg Prod.snd h) ⟨i, hi⟩)
    have a := colLen_le_card l i
    have a' := colLen_le_card l' i
    simp only [φ, Fin.val_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  ext ⟨a, b⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells]
  rcases lt_or_ge a J with ha | ha
  · rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hr a ha]
  rcases lt_or_ge b J with hb | hb
  · rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen, hk b hb]
  · exact ⟨fun h => absurd (l.up_left_mem ha hb h) h2, fun h => absurd (l'.up_left_mem ha hb h) h2'⟩

end Forcibly
