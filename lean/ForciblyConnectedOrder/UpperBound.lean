import ForciblyConnectedOrder.Main
import ForciblyConnectedOrder.Walk

/-!
# The upper bound `C / √n` for the fraction of forcibly connected partitions

A graphical partition is a walk with free multiplicities `h j` (file `Walk`). Those with `h 1 = 0`
number `A(n) - A(n-1)` at least. In such a walk take a size `j` with `h j ≥ 1` and trade one common
part `j` for `j` common parts `1`: the size and the walk stay the same, and `j` can be read off the
result, because it is the new `h 1`. So a walk with `h 1 = 0` and `K` sizes in use produces `K`
graphical partitions, and no two productions coincide. All but a negligible number of partitions
have at least `√(2n) / 200 - 1` sizes in use, which gives the bound with no logarithm.
-/

open Finset Real Filter Topology

namespace Forcibly

/-! ### Walks as a finite set -/

open Classical in
/-- The graphical walks of size `2 n`. -/
noncomputable def walks (n : ℕ) : Finset WalkData :=
  (GP n).map (Equiv.ofBijective ofWalk ofWalk_bijective).symm.toEmbedding

theorem mem_walks {n : ℕ} {t : WalkData} : t ∈ walks n ↔ wsize t = 2 * n ∧ Above t := by
  have h : t ∈ walks n ↔ ofWalk t ∈ GP n := by
    unfold walks
    rw [mem_map_equiv, Equiv.symm_symm, Equiv.ofBijective_apply]
  rw [h, mem_GP, card_ofWalk, graphical_ofWalk]
  exact and_congr_right fun h => ⟨fun h2 => h2.2, fun h2 => ⟨h ▸ even_two_mul n, h2⟩⟩

theorem card_walks (n : ℕ) : (walks n).card = A n := by
  rw [walks, card_map, A]

/-- The number of common parts equal to `1`. -/
def ones (t : WalkData) : ℕ := if h : 0 < t.1 then t.2.2 ⟨0, h⟩ else 0

/-- The sizes in use, `j` standing for `j + 1`. -/
def used (t : WalkData) : Finset ℕ := (univ.filter fun j : Fin t.1 => 1 ≤ t.2.2 j).map Fin.valEmbedding

theorem mem_used {t : WalkData} {j : ℕ} : j ∈ used t ↔ ∃ h : j < t.1, 1 ≤ t.2.2 ⟨j, h⟩ := by
  simp only [used, Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨a, h, rfl⟩
    exact ⟨a.2, h⟩
  · rintro ⟨h, h2⟩
    exact ⟨⟨j, h⟩, h2, rfl⟩

/-- Take one common part `1` away. -/
def lessOne (t : WalkData) : WalkData :=
  ⟨t.1, t.2.1, fun i => if (i : ℕ) = 0 then t.2.2 i - 1 else t.2.2 i⟩

/-- Trade one common part `j + 1` for `j + 1` common parts `1`. -/
def trade (t : WalkData) (j : ℕ) : WalkData :=
  ⟨t.1, t.2.1, fun i => if (i : ℕ) = 0 then j + 1 else if (i : ℕ) = j then t.2.2 i - 1 else t.2.2 i⟩

theorem wsize_mk {D : ℕ} (ξ : Fin D → ℤ) (k : Fin D → ℕ) : wsize ⟨D, ξ, k⟩ =
    D ^ 2 + ∑ j : Fin D, ((j : ℕ) + 1) * (ξ j).natAbs + 2 * ∑ j : Fin D, ((j : ℕ) + 1) * k j := rfl

theorem wsize_lessOne {t : WalkData} (h : 1 ≤ ones t) : wsize (lessOne t) + 2 = wsize t := by
  obtain ⟨D, ξ, k⟩ := t
  unfold ones at h
  split_ifs at h with h0
  · simp only at h h0
    have e : ∑ i : Fin D, ((i : ℕ) + 1) * k i =
        ∑ i : Fin D, ((i : ℕ) + 1) * (if (i : ℕ) = 0 then k i - 1 else k i) + 1 := by
      have : (1 : ℕ) = ∑ i : Fin D, if i = ⟨0, h0⟩ then 1 else 0 := by simp
      conv_rhs => rw [this]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i = ⟨0, h0⟩
      · subst hi; simp; omega
      · have : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext e)
        simp [hi, this]
    rw [lessOne, wsize_mk, wsize_mk]
    simp only
    omega
  · omega

theorem wsize_trade {t : WalkData} (h : ones t = 0) {j : ℕ} (hj : j ∈ used t) :
    wsize (trade t j) = wsize t := by
  obtain ⟨D, ξ, k⟩ := t
  obtain ⟨hjD, hk⟩ := mem_used.1 hj
  simp only at hjD hk
  have h0 : 0 < D := by omega
  simp only [ones, h0, dif_pos] at h
  have hj0 : j ≠ 0 := by
    rintro rfl
    omega
  have e : ∑ i : Fin D, ((i : ℕ) + 1) *
        (if (i : ℕ) = 0 then j + 1 else if (i : ℕ) = j then k i - 1 else k i) =
      ∑ i : Fin D, ((i : ℕ) + 1) * k i := by
    have a : (j + 1 : ℕ) = ∑ i : Fin D, if i = ⟨j, hjD⟩ then j + 1 else 0 := by simp
    have b : (j + 1 : ℕ) = ∑ i : Fin D, if i = ⟨0, h0⟩ then j + 1 else 0 := by simp
    apply Nat.add_right_cancel (m := j + 1)
    conv_lhs => rw [a]
    conv_rhs => rw [b]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i = ⟨0, h0⟩
    · subst hi
      have : (⟨0, h0⟩ : Fin D) ≠ ⟨j, hjD⟩ := fun e => hj0 (congrArg Fin.val e).symm
      simp [this, h]
    · have h1 : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext e)
      by_cases hi2 : i = ⟨j, hjD⟩
      · subst hi2
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hk
        simp only [h1, hi, if_true, if_false, hc]
        rw [Nat.add_sub_cancel_left]; ring
      · have h2 : (i : ℕ) ≠ j := fun e => hi2 (Fin.ext e)
        simp [h1, h2, hi, hi2]
  rw [trade, wsize_mk, wsize_mk]
  simp only
  rw [e]

theorem lessOne_inj {t t' : WalkData} (h : 1 ≤ ones t) (h' : 1 ≤ ones t')
    (e : lessOne t = lessOne t') : t = t' := by
  obtain ⟨D, ξ, k⟩ := t
  obtain ⟨D', ξ', k'⟩ := t'
  simp only [lessOne, Sigma.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  obtain ⟨rfl, e2⟩ := Prod.mk.inj (eq_of_heq e)
  congr 2
  funext i
  have e1 := congrFun e2 i
  by_cases hi : (i : ℕ) = 0
  · have h0 : 0 < D := by omega
    have hi' : i = ⟨0, h0⟩ := Fin.ext hi
    subst hi'
    simp only [ones, h0, dif_pos] at h h'
    simp only [if_true] at e1
    omega
  · simpa only [hi, if_false] using e1

theorem trade_inj {t t' : WalkData} (h : ones t = 0) (h' : ones t' = 0) {j j' : ℕ}
    (hj : j ∈ used t) (hj' : j' ∈ used t') (e : trade t j = trade t' j') : t = t' ∧ j = j' := by
  obtain ⟨D, ξ, k⟩ := t
  obtain ⟨D', ξ', k'⟩ := t'
  simp only [trade, Sigma.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  obtain ⟨rfl, e2⟩ := Prod.mk.inj (eq_of_heq e)
  obtain ⟨hjD, hk⟩ := mem_used.1 hj
  obtain ⟨hjD', hk'⟩ := mem_used.1 hj'
  simp only at hjD hk hjD' hk'
  have h0 : 0 < D := by omega
  simp only [ones, h0, dif_pos] at h h'
  obtain rfl : j = j' := by
    have := congrFun e2 ⟨0, h0⟩
    simpa using this
  refine ⟨?_, rfl⟩
  congr 2
  funext i
  have e1 := congrFun e2 i
  by_cases hi : (i : ℕ) = 0
  · have hi' : i = ⟨0, h0⟩ := Fin.ext hi
    subst hi'
    omega
  · by_cases hi2 : (i : ℕ) = j
    · have hi' : i = ⟨j, hjD⟩ := Fin.ext hi2
      subst hi'
      simp only [hi, if_true, if_false] at e1
      omega
    · simpa only [hi, hi2, if_false] using e1

/-- Walks with no common part `1` make up at least the increment of `A`. -/
theorem A_le_ones (n : ℕ) (hn : 1 ≤ n) :
    A n ≤ ((walks n).filter fun t => ones t = 0).card + A (n - 1) := by
  classical
  rw [← card_walks n, ← card_walks (n - 1),
    ← card_filter_add_card_filter_not (s := walks n) (fun t => ones t = 0)]
  refine Nat.add_le_add_left (card_le_card_of_injOn lessOne ?_ ?_) _
  · intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨h3, h4⟩ := mem_walks.1 h1
    have := wsize_lessOne (t := t) (by omega)
    exact mem_coe.2 (mem_walks.2 ⟨by omega, h4⟩)
  · intro t ht t' ht' e
    exact lessOne_inj (by have := (mem_filter.1 (mem_coe.1 ht)).2; omega)
      (by have := (mem_filter.1 (mem_coe.1 ht')).2; omega) e

/-- The trades never coincide: `∑ |used t| ≤ A n` over the walks with no common part `1`. -/
theorem sum_used_le (n : ℕ) :
    ∑ t ∈ (walks n).filter (fun t => ones t = 0), (used t).card ≤ A n := by
  classical
  rw [← card_sigma, ← card_walks n]
  refine card_le_card_of_injOn (fun x => trade x.1 x.2) ?_ ?_
  · rintro ⟨t, j⟩ hx
    obtain ⟨h1, hj⟩ := mem_sigma.1 (mem_coe.1 hx)
    obtain ⟨h1, h2⟩ := mem_filter.1 h1
    obtain ⟨h3, h4⟩ := mem_walks.1 h1
    exact mem_coe.2 (mem_walks.2 ⟨(wsize_trade h2 hj).trans h3, h4⟩)
  · rintro ⟨t, j⟩ hx ⟨t', j'⟩ hx' e
    obtain ⟨h1, hj⟩ := mem_sigma.1 (mem_coe.1 hx)
    obtain ⟨h1', hj'⟩ := mem_sigma.1 (mem_coe.1 hx')
    obtain ⟨rfl, rfl⟩ := trade_inj (mem_filter.1 h1).2 (mem_filter.1 h1').2 hj hj' e
    rfl

/-! ### Few partitions repeat many lengths -/

/-- The number of `i < M` with `λ (i+1) = λ (i+2)`. -/
def flat (M : ℕ) (l : YoungDiagram) : ℕ :=
  ((range M).filter fun i => l.rowLen i - l.rowLen (i + 1) = 0).card

theorem flat_count (N M K : ℕ) (hM : M ≤ N) (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (((Parts N).filter fun l => K ≤ flat M l).card : ℝ) * (x ^ N * 2 ^ K)
      ≤ (∏ i ∈ range N, 1 / (1 - x ^ (i + 1))) * ∏ i ∈ range M, (1 + (1 - x ^ (i + 1))) := by
  classical
  set S := (Parts N).filter fun l => K ≤ flat M l with hS
  let φ : YoungDiagram → (Fin N → ℕ) := fun l i => l.rowLen i - l.rowLen (i + 1)
  let u : ℕ → ℕ → ℝ := fun i r => (x ^ (i + 1)) ^ r * if i < M ∧ r = 0 then 2 else 1
  let w : (Fin N → ℕ) → ℝ := fun f => ∏ i : Fin N, u i (f i)
  have hcard : ∀ l ∈ S, l.card = N := fun l hl => mem_Parts.1 (mem_filter.1 hl).1
  have hu : ∀ i r, 0 ≤ u i r := fun i r =>
    mul_nonneg (pow_nonneg (pow_nonneg h0.le _) _) (by split_ifs <;> norm_num)
  have step1 : ∀ l ∈ S, x ^ N * 2 ^ K ≤ w (φ l) := by
    intro l hl
    have hc := hcard l hl
    have hg := (mem_filter.1 hl).2
    have e : w (φ l) = x ^ N * 2 ^ flat M l := by
      have h2 := ex_sum l 0 (Nat.zero_le _)
      rw [hc] at h2
      simp only [w, u, φ]
      rw [prod_mul_distrib]
      congr 1
      · rw [Fin.prod_univ_eq_prod_range
          (fun i => (x ^ (i + 1)) ^ (l.rowLen i - l.rowLen (i + 1))) N]
        rw [zero_mul, add_zero] at h2
        have h3 : x ^ N = x ^ ∑ i ∈ range N, ex 0 i * (l.rowLen i - l.rowLen (i + 1)) := by rw [h2]
        rw [h3, ← prod_pow_eq_pow_sum]
        refine prod_congr rfl fun i _ => ?_
        rw [← pow_mul]; simp [ex]
      · rw [Fin.prod_univ_eq_prod_range
          (fun i => if i < M ∧ l.rowLen i - l.rowLen (i + 1) = 0 then (2 : ℝ) else 1) N,
          prod_ite, prod_const_one, mul_one, prod_const]
        congr 1
        unfold flat
        congr 1
        ext i
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨_, a, b⟩; exact ⟨a, b⟩
        · rintro ⟨a, b⟩; exact ⟨by omega, a, b⟩
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hg) (pow_nonneg h0.le _)
  have hinj : Set.InjOn φ S := by
    intro l hl l' hl' h
    exact gaps_inj (hcard l hl) (hcard l' hl') fun i hi => congrFun h ⟨i, hi⟩
  have hw : ∀ f, 0 ≤ w f := fun f => prod_nonneg fun i _ => hu _ _
  have hy : ∀ i : ℕ, 0 < 1 - x ^ (i + 1) := fun i =>
    sub_pos.2 (pow_lt_one₀ h0.le h1 (by omega))
  have factor : ∀ i : ℕ, ∑ r ∈ range (N + 1), u i r ≤
      1 / (1 - x ^ (i + 1)) * if i < M then 1 + (1 - x ^ (i + 1)) else 1 := by
    intro i
    have g := geom_le (pow_nonneg h0.le (i + 1)) (sub_pos.1 (hy i)) (N + 1)
    by_cases hi : i < M
    · have e : ∑ r ∈ range (N + 1), u i r = ∑ r ∈ range (N + 1), (x ^ (i + 1)) ^ r + 1 := by
        have : (1 : ℝ) = ∑ r ∈ range (N + 1), if r = 0 then 1 else 0 := by simp
        conv_rhs => rw [this]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun r _ => ?_
        by_cases hr : r = 0
        · subst hr; simp [u, hi]; norm_num
        · simp [u, hr]
      rw [e, if_pos hi, mul_add, mul_one, one_div_mul_cancel (hy i).ne']
      linarith
    · rw [if_neg hi, mul_one]
      refine le_trans (le_of_eq (sum_congr rfl fun r _ => ?_)) g
      simp [u, hi]
  calc (S.card : ℝ) * (x ^ N * 2 ^ K) = ∑ _l ∈ S, x ^ N * 2 ^ K := by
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
    _ = ∏ i : Fin N, ∑ r ∈ range (N + 1), u i r := (prod_univ_sum _ _).symm
    _ ≤ ∏ i : Fin N, (1 / (1 - x ^ ((i : ℕ) + 1)) *
          if (i : ℕ) < M then 1 + (1 - x ^ ((i : ℕ) + 1)) else 1) :=
        prod_le_prod₀ (fun i _ => sum_nonneg fun r _ => hu _ _) fun i _ => factor i
    _ = ∏ i ∈ range N, (1 / (1 - x ^ (i + 1)) * if i < M then 1 + (1 - x ^ (i + 1)) else 1) :=
        Fin.prod_univ_eq_prod_range
          (fun i => 1 / (1 - x ^ (i + 1)) * if i < M then 1 + (1 - x ^ (i + 1)) else 1) N
    _ = _ := by
        rw [prod_mul_distrib]
        congr 1
        rw [prod_ite, prod_const_one, mul_one]
        refine prod_congr ?_ fun _ _ => rfl
        ext i
        simp only [mem_filter, mem_range]
        omega

/-- With `K` near `√N / 200`, having `K` repetitions among the first `7 K` parts is negligible. -/
theorem flat_rare (N K : ℕ) (hN : 1 ≤ N) (hKN : 7 * K ≤ N) (hlog : 160 * log N ≤ K)
    (hK : (K : ℝ) ≤ √(N : ℝ) / 200) :
    (((Parts N).filter fun l => K ≤ flat (7 * K) l).card : ℝ) ≤ E N / (N : ℝ) ^ 32 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set r := √(N : ℝ) with hrdef
  have hr0 : 0 < r := sqrt_pos.2 hN0
  have hrr : r * r = N := mul_self_sqrt hN0.le
  have hs6 : √(6 * (N : ℝ)) = √6 * r := sqrt_mul (by norm_num) _
  have h6a : 2 ≤ √(6 : ℝ) := le_sqrt_of_sq_le (by norm_num)
  have hr : 0 < √(6 * (N : ℝ)) := sqrt_pos.2 (by positivity)
  set α : ℝ := π / √(6 * N) with hα
  have hα0 : 0 < α := by positivity
  have hα2 : α ≤ 2 / r := by
    rw [hα, hs6, div_le_div_iff₀ (by positivity) hr0]
    nlinarith [pi_le_four]
  set x := exp (-α) with hx
  have h0 : 0 < x := exp_pos _
  have h1 : x < 1 := exp_neg_lt_one hα0
  have key := flat_count N (7 * K) K hKN x h0 h1
  have pw : ∀ k : ℕ, x ^ k = exp (-(α * k)) := by
    intro k; rw [hx, ← exp_nat_mul]; congr 1; ring
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hαK : α * K ≤ 1 / 100 := by
    calc α * K ≤ 2 / r * (r / 200) := mul_le_mul hα2 hK hK0 (by positivity)
      _ = 1 / 100 := by field_simp; norm_num
  have hprod : ∏ i ∈ range (7 * K), (1 + (1 - x ^ (i + 1))) ≤ exp (49 / 100 * K) := by
    have a : ∀ i ∈ range (7 * K), 1 + (1 - x ^ (i + 1)) ≤ exp (7 / 100) := by
      intro i hi
      have hi1 : ((i + 1 : ℕ) : ℝ) ≤ 7 * K := by exact_mod_cast mem_range.1 hi
      have b := add_one_le_exp (-(α * ((i + 1 : ℕ) : ℝ)))
      rw [← pw] at b
      have c : α * ((i + 1 : ℕ) : ℝ) ≤ 7 / 100 := by nlinarith
      have d := add_one_le_exp (7 / 100 : ℝ)
      linarith
    refine (prod_le_prod₀ (fun i _ => ?_) a).trans (le_of_eq ?_)
    · have := pow_le_one₀ (n := i + 1) h0.le h1.le
      linarith
    · rw [prod_const, card_range, ← exp_nat_mul]
      congr 1; push_cast; ring
  have nn : 0 ≤ ∏ i ∈ range (7 * K), (1 + (1 - x ^ (i + 1))) := prod_nonneg fun i _ => by
    have := pow_le_one₀ (n := i + 1) h0.le h1.le
    linarith
  have key2 := key.trans (mul_le_mul (prod_le α hα0 N) hprod nn (exp_pos _).le)
  have h2K : (2 : ℝ) ^ K = exp (K * log 2) := by rw [exp_nat_mul, exp_log (by norm_num)]
  rw [pw, h2K, ← exp_add, ← exp_add] at key2
  have hsq : √(6 * (N : ℝ)) ^ 2 = 6 * N := sq_sqrt (by positivity)
  have hexp : α * N + π ^ 2 / 6 / α = π * √(2 * N / 3) := by
    have e1 : √(2 * (N : ℝ) / 3) = √(6 * N) / 3 := by
      rw [show 2 * (N : ℝ) / 3 = 6 * N / 3 ^ 2 by ring, sqrt_div (by positivity),
        sqrt_sq (by norm_num)]
    rw [e1, hα]
    have e3 : π / √(6 * (N : ℝ)) * N = π * √(6 * N) / 6 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hr.ne' (by norm_num)]
      linear_combination (-π) * hsq
    rw [e3]
    field_simp
    ring
  have e2 : (N : ℝ) ^ 32 = exp (32 * log N) := by
    rw [show 32 * log (N : ℝ) = ((32 : ℕ) : ℝ) * log (N : ℝ) by push_cast; ring, exp_nat_mul,
      exp_log hN0]
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub] at key2
  refine key2.trans ?_
  rw [e2, E, ← exp_sub]
  refine exp_le_exp.2 ?_
  have hl2 := log_two_gt_d9
  rw [← hexp]
  nlinarith

theorem flat_rare_col (N K : ℕ) : ((Parts N).filter fun l => K ≤ flat (7 * K) l.transpose).card ≤
    ((Parts N).filter fun l => K ≤ flat (7 * K) l).card := by
  classical
  refine card_le_card_of_injOn YoungDiagram.transpose ?_ ?_
  · intro l hl
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hl)
    refine mem_coe.2 (mem_filter.2 ⟨mem_Parts.2 ?_, h2⟩)
    rw [← mem_Parts.1 h1]
    simp [YoungDiagram.card, YoungDiagram.transpose]
  · intro l _ l' _ e
    simpa using congrArg YoungDiagram.transpose e

/-- A partition with few repetitions among its first rows and columns uses many sizes. -/
theorem used_many (t : WalkData) (K : ℕ) (hr : flat (7 * K) (ofWalk t) < K)
    (hc : flat (7 * K) (ofWalk t).transpose < K) : K ≤ (used t).card := by
  classical
  -- the Durfee square is large
  have hD : 3 * K < t.1 := by
    by_contra hD
    have h1 : (3 * K, 3 * K) ∉ ofWalk t := fun h => hD ((diag_ofWalk t _).2 h)
    have h2 : (ofWalk t).rowLen (3 * K) ≤ 3 * K := by
      rw [YoungDiagram.mem_iff_lt_rowLen] at h1; omega
    -- the rows from `3 K` on that are not flat lose at least one cell each
    have h3 : ∀ m, ((range m).filter fun i =>
        ¬ (ofWalk t).rowLen (3 * K + i) - (ofWalk t).rowLen (3 * K + i + 1) = 0).card +
        (ofWalk t).rowLen (3 * K + m) ≤ (ofWalk t).rowLen (3 * K) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [range_add_one, filter_insert]
        have := (ofWalk t).rowLen_anti (3 * K + m) (3 * K + m + 1) (by omega)
        rw [show 3 * K + (m + 1) = 3 * K + m + 1 by omega]
        split_ifs with h
        · omega
        · rw [card_insert_of_notMem (by simp)]; omega
    have h4 := h3 (4 * K)
    have h5 := card_filter_add_card_filter_not (s := range (4 * K)) (fun i =>
      (ofWalk t).rowLen (3 * K + i) - (ofWalk t).rowLen (3 * K + i + 1) = 0)
    beta_reduce at h5
    rw [card_range] at h5
    have h6 : ((range (4 * K)).filter fun i =>
        (ofWalk t).rowLen (3 * K + i) - (ofWalk t).rowLen (3 * K + i + 1) = 0).card ≤
        flat (7 * K) (ofWalk t) := by
      refine card_le_card_of_injOn (fun i => 3 * K + i) ?_ ?_
      · intro i hi
        obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hi)
        have := mem_range.1 a
        have a2 : 3 * K + i < 7 * K := by omega
        exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 a2, b⟩)
      · intro i _ j _ e
        simpa using e
    omega
  set R := (range (7 * K)).filter fun i =>
    (ofWalk t).rowLen i - (ofWalk t).rowLen (i + 1) = 0 with hR
  set C := (range (7 * K)).filter fun i =>
    (ofWalk t).transpose.rowLen i - (ofWalk t).transpose.rowLen (i + 1) = 0 with hC
  have hsub : range (3 * K) \ (R ∪ C) ⊆ used t := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
    have hj3 := mem_range.1 h1
    have h3 : j ∉ R := fun h => h2 (mem_union_left _ h)
    have h4 : j ∉ C := fun h => h2 (mem_union_right _ h)
    have h7 : j ∈ range (7 * K) := mem_range.2 (by omega)
    have h5 : ¬ (ofWalk t).rowLen j - (ofWalk t).rowLen (j + 1) = 0 :=
      fun h => h3 (mem_filter.2 ⟨h7, h⟩)
    have h6 : ¬ (ofWalk t).colLen j - (ofWalk t).colLen (j + 1) = 0 := fun h =>
      h4 (mem_filter.2 ⟨h7, by rwa [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose]⟩)
    have a : j < t.1 := by omega
    have b : j + 1 < t.1 := by omega
    unfold ofWalk at h5 h6
    rw [rowLen_glue_lt _ _ a, rowLen_glue_lt _ _ b, tail_eq _ ⟨j, a⟩] at h5
    rw [colLen_glue_lt _ _ a, colLen_glue_lt _ _ b, tail_eq _ ⟨j, a⟩] at h6
    simp only at h5 h6
    refine mem_used.2 ⟨a, ?_⟩
    omega
  have h1 := card_le_card hsub
  have h2 := le_card_sdiff (R ∪ C) (range (3 * K))
  have h3 := card_union_le R C
  rw [card_range] at h2
  have h4 : R.card < K := hr
  have h5 : C.card < K := hc
  omega

/-! ### The bound -/

theorem increment_eventually : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (A n : ℝ) - A (n - 1) ≤ C / √n * A n := by
  classical
  obtain ⟨c, hc, hA⟩ := A_lower
  refine ⟨400 + 2 / c, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have h10 := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (10 : ℝ)
  filter_upwards [hA, ht.eventually eventually_log, ht.eventually h10, eventually_ge_atTop 2]
    with n hA hL hL10 hn
  obtain ⟨hL2, -⟩ := hL
  simp only [Function.comp] at hL10
  have hsqn : √(n : ℝ) ≤ √((2 * n : ℕ) : ℝ) :=
    sqrt_le_sqrt (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hsn0 : 0 < √(n : ℝ) := sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  set N := 2 * n with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set L := log (N : ℝ) with hLdef
  set r := √(N : ℝ) with hrdef
  have hr0 : 0 < r := sqrt_pos.2 hN0
  have hrr : r * r = N := mul_self_sqrt hN0.le
  have hrL : 60000 * L ≤ r := by nlinarith
  set K := ⌊r / 200⌋₊ with hKdef
  have hK1 : (K : ℝ) ≤ r / 200 := Nat.floor_le (by positivity)
  have hK2 : r / 200 < K + 1 := Nat.lt_floor_add_one _
  have hK3 : r / 400 ≤ K := by linarith
  have hKN : 7 * K ≤ N := by
    have : (7 : ℝ) * K ≤ N := by rw [← hrr]; nlinarith
    exact_mod_cast this
  have hrare := flat_rare N K (by omega) hKN (by linarith) hK1
  have hcol : (((Parts N).filter fun l => K ≤ flat (7 * K) l.transpose).card : ℝ) ≤
      E N / (N : ℝ) ^ 32 := le_trans (by exact_mod_cast flat_rare_col N K) hrare
  set Z := (walks n).filter fun t => ones t = 0 with hZ
  set B := Z.filter fun t => K ≤ (used t).card with hB
  have hBc : (K : ℝ) * B.card ≤ A n := by
    have h1 : K * B.card ≤ ∑ t ∈ B, (used t).card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun t ht => (mem_filter.1 ht).2
    exact_mod_cast h1.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans (sum_used_le n))
  have hbad : (Z.filter fun t => ¬ K ≤ (used t).card).card ≤
      ((Parts N).filter fun l => K ≤ flat (7 * K) l).card +
      ((Parts N).filter fun l => K ≤ flat (7 * K) l.transpose).card := by
    refine le_trans ?_ (card_union_le _ _)
    refine card_le_card_of_injOn ofWalk ?_ ofWalk_bijective.1.injOn
    intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
    have h3 := (mem_walks.1 (mem_filter.1 h1).1).1
    have h4 : ofWalk t ∈ Parts N := mem_Parts.2 ((card_ofWalk t).trans h3)
    refine mem_coe.2 ?_
    by_cases h5 : K ≤ flat (7 * K) (ofWalk t)
    · exact mem_union_left _ (mem_filter.2 ⟨h4, h5⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨h4, ?_⟩)
      by_contra h6
      exact h2 (used_many t K (by omega) (by omega))
  have hZc : (Z.card : ℝ) ≤ B.card + 2 * (E N / (N : ℝ) ^ 32) := by
    have h1 := card_filter_add_card_filter_not (s := Z) (fun t => K ≤ (used t).card)
    have h2 : (Z.card : ℝ) ≤ B.card + ((((Parts N).filter fun l => K ≤ flat (7 * K) l).card : ℝ) +
        ((Parts N).filter fun l => K ≤ flat (7 * K) l.transpose).card) := by
      exact_mod_cast h1.symm.le.trans (Nat.add_le_add_left hbad _)
    linarith
  have hE : E N / (N : ℝ) ^ 32 ≤ A n / (c * r) := by
    rw [le_div_iff₀ (by positivity)]
    calc E N / (N : ℝ) ^ 32 * (c * r) = c * (E N / (N : ℝ) ^ 31) * (r / N) := by
          field_simp
      _ ≤ (A n : ℝ) * 1 := by
          refine mul_le_mul hA ?_ (by positivity) (Nat.cast_nonneg _)
          rw [div_le_one hN0, ← hrr]
          exact le_mul_of_one_le_right hr0.le (by linarith)
      _ = (A n : ℝ) := mul_one _
  have hAn : (0 : ℝ) ≤ A n := Nat.cast_nonneg _
  have hB2 : (B.card : ℝ) ≤ 400 * A n / r := by
    rw [le_div_iff₀ hr0]
    have : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    nlinarith
  have hinc : (A n : ℝ) ≤ Z.card + A (n - 1) := by exact_mod_cast A_le_ones n (by omega)
  calc (A n : ℝ) - A (n - 1) ≤ 400 * A n / r + 2 * (A n / (c * r)) := by linarith
    _ = (400 + 2 / c) / r * A n := by field_simp
    _ ≤ (400 + 2 / c) / √n * A n := by gcongr

/-- `F(n) ≤ A(n) - A(n-1) ≤ C A(n) / √n` for all `n ≥ 2`: no logarithm. -/
theorem upper_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    (F n : ℝ) ≤ (A n : ℝ) - A (n - 1) ∧ (A n : ℝ) - A (n - 1) ≤ C / √n * A n := by
  obtain ⟨C, hC, hev⟩ := increment_eventually
  obtain ⟨m, hm⟩ := eventually_atTop.1 hev
  refine ⟨max C (√m), lt_max_of_lt_left hC, fun n hn => ⟨?_, ?_⟩⟩
  · have : (F n : ℝ) + A (n - 1) ≤ A n := by exact_mod_cast F_add_le n hn
    linarith
  have hsn : 0 < √(n : ℝ) := sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hAn : (0 : ℝ) ≤ A n := Nat.cast_nonneg _
  rcases le_total m n with h | h
  · refine (hm n h).trans ?_
    gcongr
    exact le_max_left _ _
  · have h1 : 1 ≤ max C (√(m : ℝ)) / √n := by
      rw [le_div_iff₀ hsn, one_mul]
      exact (sqrt_le_sqrt (by exact_mod_cast h)).trans (le_max_right _ _)
    have h3 : (0 : ℝ) ≤ A (n - 1) := Nat.cast_nonneg _
    nlinarith

/-- The fraction of forcibly connected partitions is at most a constant over `√n`. -/
theorem fraction_le : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (F n : ℝ) / A n ≤ C / √n := by
  obtain ⟨C, hC, h⟩ := upper_bound
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := h n hn
  rcases (Nat.cast_nonneg (α := ℝ) (A n)).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; positivity
  · rw [div_le_iff₀ h0]; exact h1.trans h2

end Forcibly
