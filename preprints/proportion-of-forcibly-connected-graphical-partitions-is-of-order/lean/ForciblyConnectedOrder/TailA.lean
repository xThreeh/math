import ForciblyConnectedOrder.Configs
import ForciblyConnectedOrder.Counting
import ForciblyConnectedOrder.ConjectureThree

/-!
# How fast the number of graphical partitions grows

`A (n + k) ≤ exp (C k / √n) A n` follows from the upper bound for `A n - A (n - 1)`. In the other
direction, `r` parts `i` below the square and `r` columns `i` to its right can be added to a
partition of side at least `i` without touching the inequalities `V i ≥ i`. Since the common parts
weigh at most `n` in all, `A (n - a)` is at most `A n / 2` once `a ≥ K √n`, and then
`A (n - a) ≤ 2 exp (- c a / √n) A n` for every `a ≤ n`.
-/

open Finset Filter Real

namespace Forcibly

theorem A_mono : Monotone A := monotone_nat_of_le_succ A_le_succ

theorem pow_le_exp_sqrt (k : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k ≤ c * exp (b * √n) := by
  have ht : Tendsto (fun n : ℕ => b * √(n : ℝ)) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hb
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k)).comp ht
  have h2 := h.eventually_le_const (show (0 : ℝ) < c * b ^ (2 * k) by positivity)
  filter_upwards [h2] with n hn
  simp only [Function.comp] at hn
  rw [mul_pow, pow_mul √(n : ℝ), sq_sqrt (Nat.cast_nonneg n), exp_neg] at hn
  have hbk : 0 < b ^ (2 * k) := by positivity
  have he := exp_pos (b * √(n : ℝ))
  rw [← div_eq_mul_inv, div_le_iff₀ he] at hn
  have : b ^ (2 * k) * (n : ℝ) ^ k ≤ b ^ (2 * k) * (c * exp (b * √n)) := by linarith
  exact le_of_mul_le_mul_left this hbk

theorem A_big : ∀ᶠ n : ℕ in atTop, exp (5 / 2 * √n) ≤ A n := by
  obtain ⟨c, hc, h⟩ := A_lower
  filter_upwards [h, pow_le_exp_sqrt 31 (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < c / 2 ^ 31 by positivity), eventually_ge_atTop 1] with n h1 h2 hn
  refine le_trans ?_ h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 3 * √(n : ℝ) ≤ π * √(2 * (2 * n : ℕ) / 3) := by
    have : √(n : ℝ) ≤ √(2 * (2 * n : ℕ) / 3) := by
      refine sqrt_le_sqrt ?_
      push_cast; linarith
    exact mul_le_mul pi_gt_three.le this (sqrt_nonneg _) pi_pos.le
  have hE : exp (3 * √(n : ℝ)) ≤ E (2 * n) := exp_le_exp.2 hs
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  push_cast
  rw [mul_pow]
  calc exp (5 / 2 * √(n : ℝ)) * (2 ^ 31 * (n : ℝ) ^ 31)
      ≤ exp (5 / 2 * √(n : ℝ)) * (2 ^ 31 * (c / 2 ^ 31 * exp (1 / 2 * √n))) := by gcongr
    _ = c * (exp (5 / 2 * √(n : ℝ)) * exp (1 / 2 * √n)) := by ring
    _ = c * exp (3 * √(n : ℝ)) := by rw [← exp_add]; congr 2; ring
    _ ≤ c * E (2 * n) := by gcongr

theorem A_pos_eventually : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < A n :=
  A_big.mono fun _ h => (exp_pos _).trans_le h

/-- The growth upwards. -/
theorem A_add_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (A (n + k) : ℝ) ≤ exp (C * k / √n) * A n := by
  obtain ⟨C, hC, h⟩ := upper_bound
  refine ⟨2 * C, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2 * C), eventually_ge_atTop 1] with n h1 h2 k
  have hs : 0 < √(n : ℝ) := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 := (h (n + (k + 1)) (by omega)).2
    rw [show n + (k + 1) - 1 = n + k by omega] at h3
    have h4 : C / √((n + (k + 1) : ℕ) : ℝ) ≤ C / √n := by
      refine div_le_div_of_nonneg_left hC.le hs (sqrt_le_sqrt ?_)
      push_cast; have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    set x := C / √(n : ℝ) with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ hs]; linarith
    have hA : (0 : ℝ) ≤ A (n + (k + 1)) := Nat.cast_nonneg _
    have h5 : (A (n + (k + 1)) : ℝ) * (1 - x) ≤ A (n + k) := by
      have := mul_le_mul_of_nonneg_right h4 hA
      linarith
    have h6 : 1 ≤ (1 - x) * exp (2 * x) := by
      have := add_one_le_exp (2 * x)
      have h7 : (1 - x) * (2 * x + 1) ≤ (1 - x) * exp (2 * x) :=
        mul_le_mul_of_nonneg_left this (by linarith)
      nlinarith
    calc (A (n + (k + 1)) : ℝ) ≤ A (n + (k + 1)) * ((1 - x) * exp (2 * x)) :=
          le_mul_of_one_le_right hA h6
      _ = A (n + (k + 1)) * (1 - x) * exp (2 * x) := by ring
      _ ≤ exp (2 * C * k / √n) * A n * exp (2 * x) :=
          mul_le_mul_of_nonneg_right (h5.trans ih) (exp_pos _).le
      _ = exp (2 * C * k / √n) * exp (2 * x) * A n := by ring
      _ = _ := by rw [← exp_add, hx]; congr 2; push_cast; ring

/-! ### Common parts -/

open Classical in
/-- Graphical, with side at least `I`. -/
noncomputable def UD (I n : ℕ) : Finset Cf := (U n).filter fun t => I ≤ t.1

theorem mem_UD {I n : ℕ} {t : Cf} : t ∈ UD I n ↔ t ∈ U n ∧ I ≤ t.1 := by
  classical exact mem_filter

theorem add_common {I n i r : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ I) (h3 : i * r ≤ n) :
    (UD I (n - i * r)).card ≤ ((UD I n).filter fun t => r ≤ t.2.1 i ∧ r ≤ t.2.2 i).card := by
  refine card_le_card_of_injOn
    (fun t => (t.1, t.2.1 + Finsupp.single i r, t.2.2 + Finsupp.single i r)) ?_ ?_
  · rintro ⟨D, m, g⟩ ht
    obtain ⟨a, b⟩ := mem_UD.1 ht
    obtain ⟨a1, a2, a3⟩ := mem_UL.1 a
    have hD : i ≤ D := h2.trans b
    refine mem_filter.2 ⟨mem_UD.2 ⟨mem_UL.2 ⟨a1.add h1 hD r r, ?_, fun j j1 j2 => ?_⟩, b⟩, ?_, ?_⟩
    · rw [size_add m g h1 hD, a2]
      have : i * (r + r) = 2 * (i * r) := by ring
      omega
    · rw [V_add m g h1 hD, sub_self, mul_zero, add_zero]
      exact a3 j j1 j2
    · simp
    · simp
  · rintro ⟨D, m, g⟩ - ⟨D', m', g'⟩ - h
    simpa using h

theorem UD_mono {I : ℕ} (hI : 1 ≤ I) {a b : ℕ} (h : a ≤ b) : (UD I a).card ≤ (UD I b).card := by
  have := add_common (I := I) (n := b) (i := 1) (r := b - a) le_rfl hI (by omega)
  rw [one_mul, show b - (b - a) = a by omega] at this
  exact this.trans (card_filter_le _ _)

theorem common_weight {n I : ℕ} {t : Cf} (ht : t ∈ U n) (Q : ℕ → ℕ) :
    ∑ i ∈ Icc 1 I, ∑ r ∈ Icc 1 (Q i), (if r ≤ t.2.1 i ∧ r ≤ t.2.2 i then i else 0) ≤ n := by
  obtain ⟨h1, h2, -⟩ := mem_UL.1 ht
  have h3 := mom_le_size h1 I
  rw [h2] at h3
  have h4 : 2 * ∑ i ∈ Icc 1 I, ∑ r ∈ Icc 1 (Q i), (if r ≤ t.2.1 i ∧ r ≤ t.2.2 i then i else 0) ≤
      mom I t.2.1 + mom I t.2.2 := by
    rw [mom, mom, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    have : ((Icc 1 (Q i)).filter fun r => r ≤ t.2.1 i ∧ r ≤ t.2.2 i).card ≤
        min (t.2.1 i) (t.2.2 i) := by
      calc _ ≤ (Icc 1 (min (t.2.1 i) (t.2.2 i))).card := by
            refine card_le_card fun r hr => ?_
            obtain ⟨a, b, c⟩ := mem_filter.1 hr
            exact mem_Icc.2 ⟨(mem_Icc.1 a).1, le_min b c⟩
        _ = _ := by simp
    have h5 := Nat.mul_le_mul_right i this
    have h6 : 2 * min (t.2.1 i) (t.2.2 i) ≤ t.2.1 i + t.2.2 i := by omega
    have h7 := Nat.mul_le_mul_right i h6
    nlinarith
  omega

/-- The average over the common parts. -/
theorem UD_drop {I n a : ℕ} (hI : 1 ≤ I) (hIa : I ≤ a) (han : a ≤ n) :
    (UD I (n - a)).card * (I * (a - I)) ≤ n * A n := by
  classical
  have h1 : ∑ i ∈ Icc 1 I, ∑ r ∈ Icc 1 (a / i), i * (UD I (n - a)).card ≤
      ∑ i ∈ Icc 1 I, ∑ r ∈ Icc 1 (a / i),
        i * ((UD I n).filter fun t => r ≤ t.2.1 i ∧ r ≤ t.2.2 i).card := by
    refine sum_le_sum fun i hi => sum_le_sum fun r hr => Nat.mul_le_mul_left _ ?_
    obtain ⟨i1, i2⟩ := mem_Icc.1 hi
    have hr2 : i * r ≤ a := by
      have := (Nat.le_div_iff_mul_le i1).1 (mem_Icc.1 hr).2
      rwa [mul_comm]
    exact (UD_mono hI (by omega)).trans (add_common i1 i2 (hr2.trans han))
  have h2 : ∑ i ∈ Icc 1 I, ∑ r ∈ Icc 1 (a / i),
      i * ((UD I n).filter fun t => r ≤ t.2.1 i ∧ r ≤ t.2.2 i).card ≤ n * A n := by
    have e : ∀ i r : ℕ, i * ((UD I n).filter fun t => r ≤ t.2.1 i ∧ r ≤ t.2.2 i).card =
        ∑ t ∈ UD I n, if r ≤ t.2.1 i ∧ r ≤ t.2.2 i then i else 0 := by
      intro i r
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    simp only [e]
    have e2 : ∑ i ∈ Icc 1 I, ∑ r ∈ Icc 1 (a / i),
        ∑ t ∈ UD I n, (if r ≤ t.2.1 i ∧ r ≤ t.2.2 i then i else 0) =
        ∑ t ∈ UD I n, ∑ i ∈ Icc 1 I, ∑ r ∈ Icc 1 (a / i),
          (if r ≤ t.2.1 i ∧ r ≤ t.2.2 i then i else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
    rw [e2]
    calc _ ≤ ∑ t ∈ UD I n, n := sum_le_sum fun t ht => common_weight (mem_UD.1 ht).1 _
      _ = (UD I n).card * n := by rw [sum_const, smul_eq_mul]
      _ ≤ A n * n := Nat.mul_le_mul_right _ (by rw [← card_U]; exact card_filter_le _ _)
      _ = _ := mul_comm _ _
  refine le_trans ?_ (h1.trans h2)
  have h3 : I * (a - I) ≤ ∑ i ∈ Icc 1 I, a / i * i := by
    calc I * (a - I) = ∑ i ∈ Icc 1 I, (a - I) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨i1, i2⟩ := mem_Icc.1 hi
        have h4 := Nat.div_add_mod a i
        have h5 := Nat.mod_lt a i1
        rw [mul_comm i] at h4
        omega
  calc _ ≤ (UD I (n - a)).card * ∑ i ∈ Icc 1 I, a / i * i := Nat.mul_le_mul_left _ h3
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; ring

/-! ### Small sides -/

theorem card_small_side (N I : ℕ) :
    ((Cs N).filter fun t => t.1 < I).card ≤ I * ((cnt (Icc 1 I) N).card * (cnt (Icc 1 I) N).card) := by
  classical
  have : (range I ×ˢ (cnt (Icc 1 I) N ×ˢ cnt (Icc 1 I) N)).card =
      I * ((cnt (Icc 1 I) N).card * (cnt (Icc 1 I) N).card) := by
    rw [card_product, card_product, card_range]
  rw [← this]
  refine card_le_card fun t ht => ?_
  obtain ⟨a, b⟩ := mem_filter.1 ht
  obtain ⟨a1, a2⟩ := mem_Cs.1 a
  have h := mom_le_size a1 I
  have hs : ∀ k ∈ Icc 1 I, 1 ≤ k := fun k hk => (mem_Icc.1 hk).1
  have hi := Icc_subset_Icc (le_refl 1) b.le
  rw [a2] at h
  unfold mom at h
  exact mem_product.2 ⟨mem_range.2 b, mem_product.2 ⟨(mem_cnt hs).2 ⟨a1.1.trans hi, by omega⟩,
    (mem_cnt hs).2 ⟨a1.2.trans hi, by omega⟩⟩⟩

theorem pow_self_le (I : ℕ) : (I : ℝ) ^ I ≤ exp I * I.factorial := by
  have := pow_div_factorial_le_exp (I : ℝ) (Nat.cast_nonneg _) I
  rwa [div_le_iff₀ (by positivity)] at this

theorem sum_Icc_le_sq (I : ℕ) : ∑ k ∈ Icc 1 I, (k : ℝ) ≤ (I : ℝ) ^ 2 := by
  calc ∑ k ∈ Icc 1 I, (k : ℝ) ≤ ∑ k ∈ Icc 1 I, (I : ℝ) :=
        sum_le_sum fun k hk => by exact_mod_cast (mem_Icc.1 hk).2
    _ = _ := by simp [sq]

theorem prod_Icc_cast (I : ℕ) : ∏ k ∈ Icc 1 I, (k : ℝ) = I.factorial := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [prod_Icc_succ_top (by omega), ih, Nat.factorial_succ]; push_cast; ring

theorem small_side : ∀ᶠ n : ℕ in atTop, ∀ N ≤ 2 * n,
    (((Cs N).filter fun t => t.1 < ⌊√(n : ℝ) / 40⌋₊).card : ℝ) ≤ A n / 4 := by
  have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 80, A_big,
    pow_le_exp_sqrt 1 (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num)]
    with n h80 hA hp N hN
  set s := √(n : ℝ) with hs
  have hsq : s ^ 2 = n := sq_sqrt (Nat.cast_nonneg n)
  set I := ⌊s / 40⌋₊ with hI
  have i1 : (I : ℝ) ≤ s / 40 := Nat.floor_le (by positivity)
  have i2 : s / 80 ≤ I := by
    have := Nat.lt_floor_add_one (s / 40); linarith
  have hI0 : (0 : ℝ) < I := by linarith
  have h1 := card_cnt_le (s := Icc 1 I) (fun k hk => (mem_Icc.1 hk).1) N
  rw [prod_Icc_cast, Nat.card_Icc, Nat.add_sub_cancel] at h1
  have h2 : (N : ℝ) + ∑ k ∈ Icc 1 I, (k : ℝ) ≤ 22000 * (I : ℝ) ^ 2 := by
    have a1 := sum_Icc_le_sq I
    have a2 : (N : ℝ) ≤ 2 * n := by exact_mod_cast hN
    have a3 : s ≤ 80 * I := by linarith
    have a4 : s ^ 2 ≤ (80 * I) ^ 2 := by gcongr
    nlinarith
  have h3 : ((cnt (Icc 1 I) N).card : ℝ) ≤ exp (12 * I) := by
    have b0 : (0 : ℝ) < (I : ℝ) ^ (2 * I) := by positivity
    have b1 : ((N : ℝ) + ∑ k ∈ Icc 1 I, (k : ℝ)) ^ I ≤ (22000 * (I : ℝ) ^ 2) ^ I :=
      pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)) h2 _
    have b2 := pow_self_le I
    have b3 : (I : ℝ) ^ (2 * I) ≤ exp (2 * I) * ((I.factorial : ℝ) * I.factorial) := by
      calc (I : ℝ) ^ (2 * I) = (I : ℝ) ^ I * (I : ℝ) ^ I := by rw [two_mul, pow_add]
        _ ≤ (exp I * I.factorial) * (exp I * I.factorial) := by gcongr
        _ = _ := by rw [two_mul, exp_add]; ring
    have b4 : (22000 : ℝ) ^ I ≤ exp (10 * I) := by
      have : (22000 : ℝ) ≤ exp 10 := by
        have h := exp_one_gt_d9
        have e : exp (10 : ℝ) = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
        rw [e]
        calc (22000 : ℝ) ≤ 2.7182 ^ 10 := by norm_num
          _ ≤ _ := by gcongr; linarith
      calc (22000 : ℝ) ^ I ≤ exp 10 ^ I := by gcongr
        _ = _ := by rw [← exp_nat_mul]; congr 1; ring
    refine le_of_mul_le_mul_right ?_ b0
    calc ((cnt (Icc 1 I) N).card : ℝ) * (I : ℝ) ^ (2 * I)
        ≤ (cnt (Icc 1 I) N).card * (exp (2 * I) * ((I.factorial : ℝ) * I.factorial)) := by gcongr
      _ = exp (2 * I) * ((cnt (Icc 1 I) N).card * ((I.factorial : ℝ) * I.factorial)) := by ring
      _ ≤ exp (2 * I) * (22000 * (I : ℝ) ^ 2) ^ I := by gcongr; exact h1.trans b1
      _ = exp (2 * I) * (22000 ^ I * (I : ℝ) ^ (2 * I)) := by rw [mul_pow, ← pow_mul]
      _ ≤ exp (2 * I) * (exp (10 * I) * (I : ℝ) ^ (2 * I)) := by gcongr
      _ = exp (12 * I) * (I : ℝ) ^ (2 * I) := by
        rw [← mul_assoc, ← exp_add]; congr 2; ring
  have h4 : (((Cs N).filter fun t => t.1 < I).card : ℝ) ≤
      I * ((cnt (Icc 1 I) N).card * (cnt (Icc 1 I) N).card) := by
    exact_mod_cast card_small_side N I
  have hIn : (I : ℝ) ≤ n := by rw [← hsq]; nlinarith
  calc _ ≤ (I : ℝ) * ((cnt (Icc 1 I) N).card * (cnt (Icc 1 I) N).card) := h4
    _ ≤ (1 / 4 * exp (1 / 2 * s)) * (exp (12 * I) * exp (12 * I)) := by
        gcongr
        rw [pow_one] at hp
        exact hIn.trans hp
    _ = exp (1 / 2 * s + (12 * I + 12 * I)) / 4 := by rw [exp_add, exp_add]; ring
    _ ≤ exp (5 / 2 * s) / 4 := by gcongr; linarith
    _ ≤ _ := by gcongr

/-! ### Decay downwards -/

theorem A_half : ∀ᶠ n : ℕ in atTop, ∀ a ≤ n, 640 * √n ≤ a → (A (n - a) : ℝ) ≤ A n / 2 := by
  classical
  have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 80, small_side] with n h80 hsm a ha hKa
  set s := √(n : ℝ) with hs
  have hsq : s ^ 2 = n := sq_sqrt (Nat.cast_nonneg n)
  set I := ⌊s / 40⌋₊ with hI
  have i1 : (I : ℝ) ≤ s / 40 := Nat.floor_le (by positivity)
  have i2 : s / 80 ≤ I := by
    have := Nat.lt_floor_add_one (s / 40); linarith
  have hI1 : 1 ≤ I := by
    have : (0 : ℝ) < I := by linarith
    exact_mod_cast this
  have hIa : I ≤ a := by
    have : (I : ℝ) ≤ a := by linarith
    exact_mod_cast this
  have h1 : ((UD I (n - a)).card : ℝ) * (I * ((a : ℝ) - I)) ≤ n * A n := by
    have := UD_drop hI1 hIa ha
    have h : (((UD I (n - a)).card * (I * (a - I)) : ℕ) : ℝ) ≤ (n * A n : ℕ) := by exact_mod_cast this
    push_cast [hIa] at h; exact h
  have h2 : 4 * (n : ℝ) ≤ I * ((a : ℝ) - I) := by
    have : s / 80 * (320 * s) ≤ I * ((a : ℝ) - I) := by
      refine mul_le_mul i2 (by linarith) (by positivity) (Nat.cast_nonneg _)
    nlinarith
  have hn0 : (0 : ℝ) < n := by rw [← hsq]; positivity
  have h3 : ((UD I (n - a)).card : ℝ) ≤ A n / 4 := by
    have h4 : ((UD I (n - a)).card : ℝ) * (4 * n) ≤ n * A n :=
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans h1
    refine le_of_mul_le_mul_right (a := 4 * (n : ℝ)) ?_ (by positivity)
    linarith
  have h5 := hsm (2 * (n - a)) (by omega)
  have h6 : A (n - a) ≤ (UD I (n - a)).card +
      ((Cs (2 * (n - a))).filter fun t => t.1 < I).card := by
    rw [← card_U]
    refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
    by_cases h : I ≤ t.1
    · exact mem_union_left _ (mem_UD.2 ⟨ht, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨(mem_filter.1 ht).1, not_le.1 h⟩)
  have h7 : (A (n - a) : ℝ) ≤ (UD I (n - a)).card +
      ((Cs (2 * (n - a))).filter fun t => t.1 < I).card := by exact_mod_cast h6
  linarith

theorem A_decay : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ a ≤ n,
    (A (n - a) : ℝ) ≤ 2 * exp (-(c * a / √n)) * A n := by
  obtain ⟨N0, h0⟩ := eventually_atTop.1 A_half
  have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨log 2 / 641, by have := log_pos one_lt_two; positivity, ?_⟩
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop N0] with n h1 h2 a ha
  set s := √(n : ℝ) with hs
  set b := ⌈640 * s⌉₊ with hb
  have b1 : 640 * s ≤ b := Nat.le_ceil _
  have b2 : (b : ℝ) ≤ 641 * s := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 640 * s by positivity); linarith
  have hbN : N0 ≤ b := by
    have : (N0 : ℝ) ≤ b := by linarith
    exact_mod_cast this
  have hb0 : (0 : ℝ) < b := by linarith
  have hb0' : 0 < b := by exact_mod_cast hb0
  have key : ∀ k : ℕ, k * b ≤ n → (A (n - k * b) : ℝ) ≤ (1 / 2) ^ k * A n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have e : (k + 1) * b = k * b + b := by ring
      have h3 := h0 (n - k * b) (by omega) b (by omega) (by
        refine le_trans ?_ b1
        have : √((n - k * b : ℕ) : ℝ) ≤ s := sqrt_le_sqrt (by exact_mod_cast Nat.sub_le _ _)
        linarith)
      rw [show n - (k + 1) * b = n - k * b - b by omega]
      have := ih (by omega)
      rw [pow_succ]; linarith
  have hk : a / b * b ≤ a := Nat.div_mul_le_self a b
  have h3 := key (a / b) (hk.trans ha)
  have h4 : (A (n - a) : ℝ) ≤ A (n - a / b * b) := by
    exact_mod_cast A_mono (by omega)
  refine (h4.trans h3).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hl := log_pos one_lt_two
  have e : (1 / 2 : ℝ) ^ (a / b) = exp (-(log 2 * (a / b : ℕ))) := by
    rw [← exp_log (show (0 : ℝ) < (1 / 2) ^ (a / b) by positivity), log_pow]
    congr 1; rw [one_div, log_inv]; ring
  have e2 : (2 : ℝ) * exp (-(log 2 / 641 * a / s)) = exp (log 2 - log 2 / 641 * a / s) := by
    rw [sub_eq_add_neg, exp_add, exp_log (by norm_num)]
  rw [e, e2]
  refine exp_le_exp.2 ?_
  have h5 : (a : ℝ) / b ≤ (a / b : ℕ) + 1 := by
    rw [div_le_iff₀ hb0]
    have := Nat.lt_div_mul_add (a := a) hb0'
    have h6 : (a : ℝ) < (a / b : ℕ) * b + b := by exact_mod_cast this
    linarith
  have h6 : (a : ℝ) / (641 * s) ≤ a / b := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb0 b2
  have h7 : log 2 / 641 * a / s = log 2 * (a / (641 * s)) := by field_simp
  rw [h7]
  nlinarith

end Forcibly
