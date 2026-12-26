import ForciblyConnectedOrder.Scales
import ForciblyConnectedOrder.LargeScale
import ForciblyConnectedOrder.LowerStep
import ForciblyConnectedOrder.UpperBound

/-!
# The lower bound

At least a fixed fraction of the graphical partitions of `2 n` have a first difference of order
`√n`. Adding ones to them gives walks from which a bounded number of ones can be moved to reach a
forcibly connected partition, so `F n ≥ c * A n / √n`. With `fraction_le` this gives the exact order
of `F n / A n`.
-/

open Finset Real Filter

namespace Forcibly

theorem inv_sq_tail (J : ℕ) (hJ : 2 ≤ J) (N : ℕ) :
    ∑ j ∈ Icc J N, ((j : ℝ) ^ 2)⁻¹ ≤ 1 / ((J : ℝ) - 1) := by
  have hJR : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have key : ∀ k : ℕ, ∑ j ∈ Icc J (J + k), ((j : ℝ) ^ 2)⁻¹ ≤ 1 / ((J : ℝ) - 1) - 1 / (J + k) := by
    intro k
    induction k with
    | zero =>
      rw [add_zero, Icc_self, sum_singleton, Nat.cast_zero, add_zero, div_sub_div _ _ (by linarith)
        (by linarith), ← one_div, div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    | succ k ih =>
      rw [← add_assoc, sum_Icc_succ_top (by omega)]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have : ((((J + k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ 1 / ((J : ℝ) + k) - 1 / (J + (k + 1 : ℕ)) := by
        push_cast
        rw [div_sub_div _ _ (by linarith) (by linarith), ← one_div,
          div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      linarith
  rcases le_or_gt J N with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine (key k).trans (sub_le_self _ (by positivity))
  · rw [Icc_eq_empty (by omega), sum_empty]
    exact div_nonneg zero_le_one (by linarith)

/-- Most graphical partitions have a controlled difference at every scale. -/
theorem controlled : ∃ (J : ℕ) (R : ℝ), 20 ≤ J ∧ 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∃ W ⊆ U n,
    (A n : ℝ) / 4 ≤ W.card ∧ ∀ t ∈ W, 1 ≤ t.1 ∧ (mom J t.2.2 : ℝ) ≤ J * (R * √n) ∧
      ∀ j, J ≤ j → j ≤ 2 * n → Tm j t ≤ hh n j := by
  classical
  obtain ⟨j0, hsc⟩ := scales
  obtain ⟨c, hc, hg⟩ := good_g
  set J := max j0 20 with hJ
  have hJ20 : 20 ≤ J := le_max_right _ _
  have hJR : (20 : ℝ) ≤ J := by exact_mod_cast hJ20
  have hexp : Tendsto (fun R : ℝ => exp (-(c * R))) atTop (nhds 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  obtain ⟨R, hR1, hR0⟩ := ((hexp.eventually_le_const
    (show (0 : ℝ) < 1 / (16 * J) by positivity)).and (eventually_gt_atTop 0)).exists
  refine ⟨J, R, hJ20, hR0, ?_⟩
  have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsc, hg, small_side, large_scale, ht.eventually_ge_atTop 40,
    ht.eventually_ge_atTop (J / R)] with n h1 h2 h3 h4 h5 h6
  have hS0 : 0 < √(n : ℝ) := by linarith
  have hA : (0 : ℝ) ≤ A n := Nat.cast_nonneg _
  have hD1 : 1 ≤ ⌊√(n : ℝ) / 40⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hUC : U n ⊆ Cs (2 * n) := fun t ht => mem_Cs.2 ⟨(mem_UL.1 ht).1, (mem_UL.1 ht).2.1⟩
  set W := (U n).filter fun t => 1 ≤ t.1 ∧ (mom J t.2.2 : ℝ) ≤ J * (R * √n) ∧
      ∀ j, J ≤ j → j ≤ 2 * n → Tm j t ≤ hh n j with hW
  refine ⟨W, filter_subset _ _, ?_, fun t ht => (mem_filter.1 ht).2⟩
  set E1 := (Cs (2 * n)).filter fun t => t.1 < ⌊√(n : ℝ) / 40⌋₊
  set E2 := (U n).filter fun t => (J : ℝ) * (R * √n) < mom J t.2.2
  set E3 := ((Icc J n).filter fun j => j ^ 5 ≤ n).biUnion fun j =>
    (U n).filter fun t => 2 * j ≤ t.1 ∧ hh n j < Tm j t ∧ Tm (2 * j) t ≤ hh n (2 * j)
  set E4 := (U n).filter fun t => ∃ j ∈ Icc 1 (2 * n), n < j ^ 5 ∧ hh n j < Tm j t
  have hcov : U n ⊆ W ∪ (E1 ∪ (E2 ∪ (E3 ∪ E4))) := by
    intro t htU
    simp only [mem_union]
    by_cases e1 : t.1 < ⌊√(n : ℝ) / 40⌋₊
    · exact Or.inr (Or.inl (mem_filter.2 ⟨hUC htU, e1⟩))
    by_cases e2 : (J : ℝ) * (R * √n) < mom J t.2.2
    · exact Or.inr (Or.inr (Or.inl (mem_filter.2 ⟨htU, e2⟩)))
    by_cases e3 : ∀ j, J ≤ j → j ≤ 2 * n → Tm j t ≤ hh n j
    · exact Or.inl (mem_filter.2 ⟨htU, by omega, not_lt.1 e2, e3⟩)
    refine Or.inr (Or.inr (Or.inr ?_))
    push Not at e3
    set B := (Icc J (2 * n)).filter fun j => hh n j < Tm j t with hB
    have hBn : B.Nonempty := by
      obtain ⟨j, a, b, d⟩ := e3
      exact ⟨j, mem_filter.2 ⟨mem_Icc.2 ⟨a, b⟩, d⟩⟩
    obtain ⟨a, b⟩ := mem_filter.1 (B.max'_mem hBn)
    have hmax : ∀ i ∈ B, i ≤ B.max' hBn := fun i hi => B.le_max' i hi
    generalize B.max' hBn = j at a b hmax
    obtain ⟨a1, a2⟩ := mem_Icc.1 a
    by_cases h5 : j ^ 5 ≤ n
    · refine Or.inl (mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_Icc.2 ⟨a1, ?_⟩, h5⟩, ?_⟩)
      · exact (Nat.le_self_pow (by norm_num) j).trans h5
      have hj20 : 20 ≤ j := hJ20.trans a1
      have h7 : (80 * j) ^ 2 ≤ n := by
        refine le_trans ?_ h5
        have : 20 ^ 3 ≤ j ^ 3 := Nat.pow_le_pow_left hj20 3
        calc (80 * j) ^ 2 = 6400 * j ^ 2 := by ring
          _ ≤ j ^ 3 * j ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = j ^ 5 := by ring
      have h8 : (80 : ℝ) * j ≤ √(n : ℝ) := le_sqrt_of_sq_le (by exact_mod_cast h7)
      have h9 : 2 * j ≤ ⌊√(n : ℝ) / 40⌋₊ := Nat.le_floor (by push_cast; linarith)
      refine mem_filter.2 ⟨htU, by omega, b, ?_⟩
      by_contra hcon
      have h10 : 2 * j ≤ 2 * n := by nlinarith
      have := hmax (2 * j) (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, h10⟩, not_le.1 hcon⟩)
      omega
    · exact Or.inr (mem_filter.2 ⟨htU, j, mem_Icc.2 ⟨by omega, a2⟩, not_le.1 h5, b⟩)
  have c1 : (E1.card : ℝ) ≤ A n / 4 := h3 _ le_rfl
  have c2 : (E2.card : ℝ) ≤ A n / 8 := by
    refine (h2 J (R * √n) (by omega) ?_).trans ?_
    · rw [div_le_iff₀ hR0] at h6; linarith
    · have e : c * (R * √(n : ℝ)) / √n = c * R := by field_simp
      rw [e]
      have : 2 * (J : ℝ) * exp (-(c * R)) ≤ 1 / 8 := by
        rw [le_div_iff₀ (by positivity)] at hR1; linarith
      have := mul_le_mul_of_nonneg_right this hA
      linarith
  have c3 : (E3.card : ℝ) ≤ A n / 16 := by
    have a1 : (E3.card : ℝ) ≤ ∑ j ∈ (Icc J n).filter fun j => j ^ 5 ≤ n,
        (((U n).filter fun t => 2 * j ≤ t.1 ∧ hh n j < Tm j t ∧
          Tm (2 * j) t ≤ hh n (2 * j)).card : ℝ) := by exact_mod_cast card_biUnion_le
    have a2 : ∑ j ∈ (Icc J n).filter fun j => j ^ 5 ≤ n, (A n : ℝ) * ((j : ℝ) ^ 2)⁻¹ ≤
        ∑ j ∈ Icc J n, (A n : ℝ) * ((j : ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    have a3 := inv_sq_tail J (by omega) n
    have a4 : 1 / ((J : ℝ) - 1) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have a5 := mul_le_mul_of_nonneg_left (a3.trans a4) hA
    rw [mul_sum] at a5
    refine a1.trans ((sum_le_sum fun j hj => ?_).trans (a2.trans (a5.trans (by linarith))))
    obtain ⟨b1, b2⟩ := mem_filter.1 hj
    exact h1 j ((le_max_left _ _).trans (mem_Icc.1 b1).1) b2
  have c4 : (E4.card : ℝ) ≤ A n / 8 :=
    h4 (hh n) (fun j _ => le_rfl) E4 ((filter_subset _ _).trans hUC)
      fun t ht => (mem_filter.1 ht).2
  have c5 : (A n : ℝ) ≤ W.card + (E1.card + (E2.card + (E3.card + E4.card))) := by
    rw [← card_U]
    have := (card_le_card hcov).trans (card_union_le _ _)
    have x1 := card_union_le E1 (E2 ∪ (E3 ∪ E4))
    have x2 := card_union_le E2 (E3 ∪ E4)
    have x3 := card_union_le E3 E4
    exact_mod_cast (by omega : (U n).card ≤ W.card + (E1.card + (E2.card + (E3.card + E4.card))))
  linarith

theorem abel_sum (x : ℕ → ℝ) (N : ℕ) : ∑ k ∈ Icc 1 N, x k =
    ∑ j ∈ Icc 1 N, (∑ k ∈ Icc 1 j, (k : ℝ) * x k) / (j * (j + 1)) +
      (∑ k ∈ Icc 1 N, (k : ℝ) * x k) / (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega) (fun j => _ / _),
      sum_Icc_succ_top (by omega) (fun k => (k : ℝ) * x k)]
    push_cast
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem Tm_eq (j : ℕ) (t : Cf) :
    Tm j t = ∑ k ∈ Icc 1 j, (k : ℝ) * ((t.2.1 k : ℝ) - t.2.2 k) := by
  rw [Tm, mom, mom]; push_cast
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem V_one {t : Cf} (h : Fits t) {N : ℕ} (hN : t.1 ≤ N) :
    (V t 1 : ℝ) = ∑ k ∈ Icc 1 N, ((t.2.1 k : ℝ) - t.2.2 k) := by
  rw [V]; push_cast
  rw [← sum_subset (Icc_subset_Icc le_rfl hN)]
  · refine sum_congr rfl fun k hk => ?_
    rw [min_eq_left (by exact_mod_cast (mem_Icc.1 hk).1), one_mul]
  · intro k _ hk
    rw [zero_of_supp h.1 hk, zero_of_supp h.2 hk]; simp

/-- A fixed fraction of the graphical partitions have first difference of order `√n`. -/
theorem first_small : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ W ⊆ U n,
    (A n : ℝ) / 4 ≤ W.card ∧ ∀ t ∈ W, 1 ≤ t.1 ∧ (V t 1 : ℝ) ≤ C * √n := by
  obtain ⟨J, R, hJ, hR, h⟩ := controlled
  have hsum : Summable fun j : ℕ => (((j : ℝ) ^ (1 / 16 : ℝ)) ^ 18)⁻¹ := by
    have : Summable fun j : ℕ => (j : ℝ) ^ (-(9 / 8) : ℝ) := summable_nat_rpow.2 (by norm_num)
    refine this.congr fun j => ?_
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _), ← rpow_neg (Nat.cast_nonneg _)]
    norm_num
  set Z := ∑' j : ℕ, (((j : ℝ) ^ (1 / 16 : ℝ)) ^ 18)⁻¹ with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  set B : ℝ := J + J * R + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B * (Z + 1), by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop J] with n ⟨W, hWU, hWc, hW⟩ hnJ
  refine ⟨W, hWU, hWc, fun t ht => ⟨(hW t ht).1, ?_⟩⟩
  obtain ⟨-, w2, w3⟩ := hW t ht
  obtain ⟨u1, u2, -⟩ := mem_UL.1 (hWU ht)
  set S := √(n : ℝ) with hS
  have hS0 : 0 ≤ S := sqrt_nonneg _
  have hu1 : ∀ j : ℕ, 1 ≤ j → 1 ≤ (j : ℝ) ^ (1 / 16 : ℝ) := fun j hj =>
    one_le_rpow (by exact_mod_cast hj) (by norm_num)
  have bd : ∀ j, 1 ≤ j → j ≤ 2 * n → Tm j t ≤ B * S * ((j : ℝ) ^ (1 / 16 : ℝ)) ^ 14 := by
    intro j j1 j2
    have p1 : 1 ≤ ((j : ℝ) ^ (1 / 16 : ℝ)) ^ 14 := one_le_pow₀ (hu1 j j1)
    rcases le_or_gt J j with h1 | h1
    · refine (w3 j h1 j2).trans ?_
      unfold hh
      have : 1 ≤ B := by rw [hB]; have : 0 ≤ (J : ℝ) + J * R := by positivity
                         linarith
      have := mul_le_mul_of_nonneg_right this
        (show 0 ≤ S * ((j : ℝ) ^ (1 / 16 : ℝ)) ^ 14 by positivity)
      linarith
    · have h2 := w3 J le_rfl (by omega)
      have h3 : hh n J ≤ J * S := by
        unfold hh
        refine mul_le_mul_of_nonneg_right ?_ hS0
        conv_rhs => rw [← w_pow J]
        exact pow_le_pow_right₀ (hu1 J (by omega)) (by norm_num)
      have h4 : (mom j t.2.1 : ℝ) ≤ mom J t.2.1 := by exact_mod_cast mom_mono h1.le _
      have h5 : (0 : ℝ) ≤ mom j t.2.2 := Nat.cast_nonneg _
      have h6 : Tm j t ≤ B * S := by
        unfold Tm at h2 ⊢
        have : B * S = J * S + J * (R * S) + S := by rw [hB]; ring
        linarith
      exact h6.trans (le_mul_of_one_le_right (by positivity) p1)
  have hD : t.1 ≤ 2 * n := by
    have : t.1 ^ 2 ≤ 2 * n := by rw [← u2, size]; omega
    exact (Nat.le_self_pow (by norm_num) _).trans this
  rw [V_one u1 hD, abel_sum]
  simp only [← Tm_eq]
  have t1 : ∀ j ∈ Icc 1 (2 * n), Tm j t / (j * (j + 1)) ≤
      B * S * (((j : ℝ) ^ (1 / 16 : ℝ)) ^ 18)⁻¹ := by
    intro j hj
    obtain ⟨j1, j2⟩ := mem_Icc.1 hj
    have h1 := bd j j1 j2
    have h2 := hu1 j j1
    have h3 := w_pow j
    set u := (j : ℝ) ^ (1 / 16 : ℝ) with hu
    have hu0 : 0 < u := by linarith
    have hj0 : (0 : ℝ) < j := by exact_mod_cast j1
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    rw [mul_assoc (B * S)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← h3]
    calc u ^ 14 = (u ^ 18)⁻¹ * (u ^ 16 * u ^ 16) := by field_simp
      _ ≤ _ := by gcongr; linarith
  have t2 : Tm (2 * n) t / ((2 * n : ℕ) + 1) ≤ B * S := by
    have h1 := bd (2 * n) (by omega) le_rfl
    have h2 : ((((2 * n : ℕ) : ℝ)) ^ (1 / 16 : ℝ)) ^ 14 ≤ ((2 * n : ℕ) : ℝ) := by
      conv_rhs => rw [← w_pow (2 * n)]
      exact pow_le_pow_right₀ (hu1 _ (by omega)) (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have t3 : ∑ j ∈ Icc 1 (2 * n), (((j : ℝ) ^ (1 / 16 : ℝ)) ^ 18)⁻¹ ≤ Z :=
    hsum.sum_le_tsum _ fun _ _ => by positivity
  have t4 := sum_le_sum t1
  rw [← mul_sum] at t4
  have t5 := mul_le_mul_of_nonneg_left t3 (show 0 ≤ B * S by positivity)
  have : B * (Z + 1) * S = B * S * Z + B * S := by ring
  linarith

/-- Adding `r` to both multiplicities of `1` in a partition with small first difference. -/
theorem raised {n r : ℕ} {t : Cf} (ht : t ∈ U n) (hD : 1 ≤ t.1) (hV : V t 1 ≤ r) :
    let t' : Cf := (t.1, t.2.1 + Finsupp.single 1 r, t.2.2 + Finsupp.single 1 r)
    toWalk t' ∈ (walks (n + r)) ∧ ∃ a ≤ r, Droppable (toWalk t') a := by
  classical
  intro t'
  obtain ⟨D, m, g⟩ := t
  obtain ⟨h1, h2, h3⟩ := mem_UL.1 ht
  dsimp only at hD
  have o : Fits t' := h1.add le_rfl hD r r
  have v : ∀ i, V t' i = V (D, m, g) i := fun i => by
    have := V_add m g le_rfl hD r r i
    rw [sub_self, mul_zero, add_zero] at this
    exact this
  refine ⟨(toWalk_mem o).2 (mem_UL.2 ⟨o, ?_, fun i i1 i2 => ?_⟩), ?_⟩
  · have := size_add m g le_rfl hD r r
    change size t' = _ at this
    rw [this, h2]; ring
  · rw [v]; exact h3 i i1 i2
  obtain ⟨i, hi, hmin⟩ := exists_min_image (Icc 1 D) (fun i => V (D, m, g) i - i) ⟨1, mem_Icc.2 ⟨le_rfl, hD⟩⟩
  obtain ⟨i1, i2⟩ := mem_Icc.1 hi
  have s0 := h3 i i1 i2
  have s1 := hmin 1 (mem_Icc.2 ⟨le_rfl, hD⟩)
  set a := ((V (D, m, g) i - i) / 2).toNat with ha
  have har : a ≤ r := by push_cast at s1; omega
  refine ⟨a, har, ?_, ?_, i - 1, ?_, ?_⟩
  · refine har.trans ?_
    have hD' : 0 < (toWalk t').1 := hD
    rw [unitParts, dif_pos hD']
    have e1 : t'.2.1 1 = m 1 + r := by simp [t']
    have e2 : t'.2.2 1 = g 1 + r := by simp [t']
    simp only [toWalk, zero_add, e1, e2]
    omega
  · intro k hk
    have := hmin (k + 1) (mem_Icc.2 ⟨by omega, hk⟩)
    rw [walk_toWalk, v]
    push_cast at this; omega
  · change i - 1 < D; omega
  · rw [walk_toWalk, v, Nat.sub_add_cancel i1]
    omega

/-- **Lower bound.** Forcibly connected partitions are at least a fixed multiple of `1 / √n` of the
graphical partitions of `2 n`. -/
theorem lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c / √n * A n ≤ F n := by
  classical
  obtain ⟨C, hC, h⟩ := first_small
  obtain ⟨K, hK, hA⟩ := A_add_le
  refine ⟨1 / (4 * (C + 2) * exp (2 * K * (C + 1))), by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h.and hA)
  filter_upwards [ht.eventually_ge_atTop (4 * (C + 1) / 3), ht.eventually_ge_atTop 1,
    eventually_ge_atTop (4 * n0)] with N h1 h2 h3
  set S := √(N : ℝ) with hS
  have hSN : S ^ 2 = N := sq_sqrt (Nat.cast_nonneg _)
  set r := ⌈C * S⌉₊ with hr
  have r1 : C * S ≤ r := Nat.le_ceil _
  have r2 : (r : ℝ) ≤ (C + 1) * S := by
    have := Nat.ceil_lt_add_one (show 0 ≤ C * S by positivity)
    linarith
  have r3 : (r : ℝ) ≤ 3 / 4 * N := by
    refine r2.trans ?_
    rw [← hSN]
    rw [div_le_iff₀ (by norm_num)] at h1
    nlinarith
  have r4 : r ≤ N := by
    have : (r : ℝ) ≤ N := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact_mod_cast this
  obtain ⟨n, hNn⟩ := Nat.exists_eq_add_of_le' r4
  have hNR : (N : ℝ) = n + r := by exact_mod_cast hNn
  have n1 : (N : ℝ) ≤ 4 * n := by linarith
  have n2 : N ≤ 4 * n := by exact_mod_cast n1
  obtain ⟨⟨W, hWU, hWc, hW⟩, hAn⟩ := hn0 n (by omega)
  have hSn : S ≤ 2 * √(n : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hSN, mul_pow, sq_sqrt (Nat.cast_nonneg _)]; linarith
  have hn0' : 0 < √(n : ℝ) := by linarith
  have hnS : √(n : ℝ) ≤ S := 
    sqrt_le_sqrt (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have cW : W.card ≤ (r + 1) * F N := by
    refine le_trans ?_ (lower_step N r)
    refine card_le_card_of_injOn
      (fun t => toWalk (t.1, t.2.1 + Finsupp.single 1 r, t.2.2 + Finsupp.single 1 r)) ?_ ?_
    · intro t ht
      obtain ⟨a, b⟩ := hW t ht
      have hv : (V t 1 : ℝ) ≤ ((r : ℤ) : ℝ) := by
        push_cast
        exact b.trans ((mul_le_mul_of_nonneg_left hnS hC.le).trans r1)
      obtain ⟨c1, c2⟩ := raised (hWU ht) a (by exact_mod_cast hv)
      rw [← hNn] at c1
      exact mem_filter.2 ⟨c1, c2⟩
    · intro s hs t ht hst
      have os : Fits s := (mem_UL.1 (hWU hs)).1
      have ot : Fits t := (mem_UL.1 (hWU ht)).1
      have := toWalk_inj (os.add le_rfl (hW s hs).1 r r) (ot.add le_rfl (hW t ht).1 r r) hst
      obtain ⟨e1, e2⟩ := Prod.mk.inj this
      obtain ⟨e3, e4⟩ := Prod.mk.inj e2
      exact Prod.ext e1 (Prod.ext (add_right_cancel e3) (add_right_cancel e4))
  have cW' : (W.card : ℝ) ≤ (r + 1) * F N := by exact_mod_cast cW
  have g1 : (A N : ℝ) ≤ exp (2 * K * (C + 1)) * A n := by
    have hA1 := hAn r
    rw [← hNn] at hA1
    refine hA1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (Nat.cast_nonneg _))
    rw [div_le_iff₀ hn0']
    calc K * (r : ℝ) ≤ K * ((C + 1) * (2 * √n)) := by gcongr; exact r2.trans (by gcongr)
      _ = _ := by ring
  have g2 : (A n : ℝ) ≤ 4 * ((C + 2) * S * F N) := by
    have : ((r : ℝ) + 1) * F N ≤ (C + 2) * S * F N :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have hS0 : 0 < S := by linarith
  have g3 := g1.trans (mul_le_mul_of_nonneg_left g2 (exp_pos (2 * K * (C + 1))).le)
  rw [div_div, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **Exact order** of the proportion of forcibly connected partitions. -/
theorem exact_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c / √n ≤ (F n : ℝ) / A n ∧ (F n : ℝ) / A n ≤ C / √n := by
  obtain ⟨c, hc, h⟩ := lower_bound
  obtain ⟨C, hC, h'⟩ := fraction_le
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [h, A_pos_eventually, eventually_ge_atTop 2] with n h1 h2 h3
  exact ⟨(le_div_iff₀ h2).2 h1, h' n h3⟩

/-- The proportion falls over long steps: it is smaller at every `m ≥ K * n` than at `n`. -/
theorem falls_eventually : ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m, K * n ≤ m →
    (F m : ℝ) / A m < (F n : ℝ) / A n := by
  obtain ⟨c, C, hc, hC, h⟩ := exact_order
  obtain ⟨C', hC', h'⟩ := fraction_le
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 ((C' / c) ^ 2))
  have hK1 : (1 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hK2 : (C' / c) ^ 2 < K := (le_max_right _ _).trans_lt hK
  refine ⟨K, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with n h1 h2 m hm
  have hK1' : 1 < K := by exact_mod_cast hK1
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm : n ≤ m := le_trans (Nat.le_mul_of_pos_left n (by omega)) hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine (h' m (by omega)).trans_lt (lt_of_lt_of_le ?_ h1.1)
  rw [div_lt_div_iff₀ (sqrt_pos.2 hmR) (sqrt_pos.2 hnR)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, mul_pow, sq_sqrt hnR.le, sq_sqrt hmR.le]
  rw [div_pow, div_lt_iff₀ (by positivity)] at hK2
  have h3 : (K : ℝ) * n ≤ m := by exact_mod_cast hm
  calc C' ^ 2 * n < K * c ^ 2 * n := mul_lt_mul_of_pos_right hK2 hnR
    _ = c ^ 2 * (K * n) := by ring
    _ ≤ c ^ 2 * m := mul_le_mul_of_nonneg_left h3 (by positivity)

end Forcibly
