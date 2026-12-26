import ForciblyConnectedOrder.Flip
import ForciblyConnectedOrder.Resample
import ForciblyConnectedOrder.TailA

/-!
# The large scales

For `j ^ 5 > n` the exponential moment of the difference is bounded by exchanging `m_k` and `g_k`
one index at a time, once the configurations with a large `k * m_k` or `k * g_k` are set aside.
-/

open Finset Real Filter

namespace Forcibly

/-- Configurations where every part size has total at most `y`. -/
noncomputable def Gd (N : ℕ) (y : ℝ) : Finset Cf := by
  classical
  exact (Cs N).filter fun t => ∀ k, ((k * t.2.1 k : ℕ) : ℝ) ≤ y ∧ ((k * t.2.2 k : ℕ) : ℝ) ≤ y

theorem mem_Gd {N : ℕ} {y : ℝ} {t : Cf} : t ∈ Gd N y ↔ t ∈ Cs N ∧
    ∀ k, ((k * t.2.1 k : ℕ) : ℝ) ≤ y ∧ ((k * t.2.2 k : ℕ) : ℝ) ≤ y := by
  classical
  rw [Gd, mem_filter]

theorem Gd_flip {N : ℕ} {y : ℝ} {t : Cf} (F : Finset ℕ) (h : t ∈ Gd N y) :
    flipC F t ∈ Gd N y := by
  obtain ⟨h1, h2⟩ := mem_Gd.1 h
  obtain ⟨a, b⟩ := mem_Cs.1 h1
  refine mem_Gd.2 ⟨mem_Cs.2 ⟨a.flipC F, (size_flipC F t).trans b⟩, fun k => ?_⟩
  simp only [flipC, sw_apply]
  split_ifs
  exacts [⟨(h2 k).2, (h2 k).1⟩, h2 k]

theorem Tm_succ (j : ℕ) (t : Cf) :
    Tm (j + 1) t = Tm j t + ((j + 1 : ℕ) : ℝ) * ((t.2.1 (j + 1) : ℝ) - t.2.2 (j + 1)) := by
  simp only [Tm, mom]
  rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
  push_cast; ring

theorem moment (N : ℕ) (y l : ℝ) (j : ℕ) :
    ∑ t ∈ Gd N y, exp (l * Tm j t) ≤ exp (j * (l ^ 2 * y ^ 2 / 2)) * (Gd N y).card := by
  induction j with
  | zero => simp [Tm, mom]
  | succ j ih =>
    set d : Cf → ℝ := fun t => ((j + 1 : ℕ) : ℝ) * ((t.2.1 (j + 1) : ℝ) - t.2.2 (j + 1)) with hd
    have f1 : ∀ t, Tm j (flipC {j + 1} t) = Tm j t := by
      intro t
      have : ∀ k ∈ Icc 1 j, k ∉ ({j + 1} : Finset ℕ) := fun k hk => by
        have := (mem_Icc.1 hk).2; rw [mem_singleton]; omega
      simp only [Tm, mom, flipC]
      congr 2 <;> refine sum_congr rfl fun k hk => ?_ <;> rw [sw_apply, if_neg (this k hk)]
    have f2 : ∀ t, d (flipC {j + 1} t) = -d t := by
      intro t
      simp only [hd, flipC, sw_apply, mem_singleton, if_true]; ring
    have e1 : ∑ t ∈ Gd N y, exp (l * Tm (j + 1) t) =
        ∑ t ∈ Gd N y, exp (l * Tm j t) * exp (l * d t) :=
      sum_congr rfl fun t _ => by rw [Tm_succ, mul_add, exp_add]
    have e2 : ∑ t ∈ Gd N y, exp (l * Tm j t) * exp (l * d t) =
        ∑ t ∈ Gd N y, exp (l * Tm j t) * exp (-(l * d t)) := by
      refine sum_nbij' (flipC {j + 1}) (flipC {j + 1}) (fun t ht => Gd_flip _ ht)
        (fun t ht => Gd_flip _ ht) (fun t _ => flipC_flipC _ t) (fun t _ => flipC_flipC _ t) ?_
      intro t _
      rw [f1, f2]; congr 2; ring
    have hy : ∀ t ∈ Gd N y, |d t| ≤ y := by
      intro t ht
      obtain ⟨a, b⟩ := (mem_Gd.1 ht).2 (j + 1)
      push_cast at a b
      have a0 : (0 : ℝ) ≤ ((j : ℝ) + 1) * t.2.1 (j + 1) := by positivity
      have b0 : (0 : ℝ) ≤ ((j : ℝ) + 1) * t.2.2 (j + 1) := by positivity
      rw [abs_le]; simp only [hd]; push_cast
      constructor <;> linarith
    have e3 : ∑ t ∈ Gd N y, exp (l * Tm (j + 1) t) =
        ∑ t ∈ Gd N y, exp (l * Tm j t) * cosh (l * d t) := by
      have : ∑ t ∈ Gd N y, exp (l * Tm j t) * cosh (l * d t) =
          (∑ t ∈ Gd N y, exp (l * Tm j t) * exp (l * d t) +
            ∑ t ∈ Gd N y, exp (l * Tm j t) * exp (-(l * d t))) / 2 := by
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun t _ => by rw [cosh_eq]; ring
      rw [this, ← e2, e1]; ring
    rw [e3]
    have h1 : ∀ t ∈ Gd N y, exp (l * Tm j t) * cosh (l * d t) ≤
        exp (l ^ 2 * y ^ 2 / 2) * exp (l * Tm j t) := by
      intro t ht
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ((cosh_le_exp_half_sq _).trans (exp_le_exp.2 ?_))
        (exp_pos _).le
      have : d t ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs (d t)]; exact pow_le_pow_left₀ (abs_nonneg _) (hy t ht) 2
      rw [mul_pow]
      have := mul_le_mul_of_nonneg_left this (sq_nonneg l)
      linarith
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans (le_of_eq ?_)
    rw [← mul_assoc, ← exp_add]; congr 2; push_cast; ring

open Classical in
theorem tail_j {N j : ℕ} {y h : ℝ} (hj : 1 ≤ j) (hy : 0 < y) (hh : 0 ≤ h) :
    (((Gd N y).filter fun t => h < Tm j t).card : ℝ) ≤ exp (-(h ^ 2 / (2 * j * y ^ 2))) * p N := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  set l := h / (j * y ^ 2) with hl
  have hl0 : 0 ≤ l := by positivity
  have h1 := moment N y l j
  have h2 : (((Gd N y).filter fun t => h < Tm j t).card : ℝ) * exp (l * h) ≤
      ∑ t ∈ Gd N y, exp (l * Tm j t) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun t ht => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (exp_pos _).le)
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (mem_filter.1 ht).2.le hl0)
  have h3 : ((Gd N y).card : ℝ) ≤ p N := by
    rw [← card_Cs]; exact_mod_cast card_le_card fun t ht => (mem_Gd.1 ht).1
  refine le_of_mul_le_mul_right ?_ (exp_pos (l * h))
  refine (h2.trans h1).trans ((mul_le_mul_of_nonneg_left h3 (exp_pos _).le).trans (le_of_eq ?_))
  rw [mul_right_comm, ← exp_add]
  congr 2
  rw [hl]; field_simp; ring

theorem A_zero_pos : 1 ≤ A 0 := by
  rw [← card_U]
  refine card_pos.2 ⟨(0, 0, 0), mem_UL.2 ⟨⟨by simp, by simp⟩, by simp [size, mom], ?_⟩⟩
  intro i h1 h2; dsimp only at h2; omega

theorem p_zero_le : p 0 ≤ 1 := by
  rw [← card_Cs]
  refine card_le_one.2 ?_
  have key : ∀ t ∈ Cs 0, t = (0, 0, 0) := by
    rintro ⟨D, m, g⟩ ht
    obtain ⟨a, b⟩ := mem_Cs.1 ht
    simp only [size] at b
    have hD : D = 0 := by
      by_contra h; have : 0 < D ^ 2 := by positivity
      omega
    subst hD
    have h1 : ∀ m : ℕ →₀ ℕ, m.support ⊆ Icc 1 0 → m = 0 := fun m hm => by
      ext k; exact zero_of_supp hm (by simp)
    rw [h1 m a.1, h1 g a.2]
  intro a ha b hb
  rw [key a ha, key b hb]

theorem p_le (n : ℕ) : p (2 * n) ≤ (2 * n + 2) * A n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have := A_zero_pos; have := p_zero_le; simp only [mul_zero, zero_add]; omega
  · exact p_le_A n h

theorem ceil_half {i r : ℕ} {y : ℝ} (hi : 1 ≤ i) (hy : (i : ℝ) ≤ y) (h : y < ((i * r : ℕ) : ℝ)) :
    2 * ⌈y / (4 * i)⌉₊ ≤ r ∧ 1 ≤ ⌈y / (4 * i)⌉₊ ∧ y / 4 ≤ ((i * ⌈y / (4 * i)⌉₊ : ℕ) : ℝ) := by
  have i1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hy0 : 0 < y := by linarith
  set x := y / i with hx
  have r1 : 1 ≤ x := by rw [hx, le_div_iff₀ (by linarith)]; linarith
  have r2 : x < r := by rw [hx, div_lt_iff₀ (by linarith)]; push_cast at h; linarith
  have e : y / (4 * i) = x / 4 := by rw [hx]; field_simp
  refine ⟨?_, Nat.ceil_pos.2 (by positivity), ?_⟩
  · rw [e]
    rcases le_or_gt x 4 with h4 | h4
    · have : ⌈x / 4⌉₊ ≤ 1 := Nat.ceil_le.2 (by push_cast; linarith)
      have h5 : (1 : ℝ) < r := by linarith
      have : 1 < r := by exact_mod_cast h5
      omega
    · have h5 := Nat.ceil_lt_add_one (show 0 ≤ x / 4 by linarith)
      have h6 : ((2 * ⌈x / 4⌉₊ : ℕ) : ℝ) < r := by push_cast; linarith
      exact le_of_lt (by exact_mod_cast h6)
  · have h1 : y / (4 * i) ≤ ⌈y / (4 * i)⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h1
    push_cast; linarith

/-- Few configurations have a part size of large total. -/
theorem bad_count : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, 2 * √(n : ℝ) ≤ y →
    ((Cs (2 * n) \ Gd (2 * n) y).card : ℝ) ≤
      (4 * n + 4) * ((4 * n + 4) * exp (-(c * y / √n)) * A n) := by
  classical
  obtain ⟨c, hc, h⟩ := A_decay
  refine ⟨c / 4, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1 y hy
  have hn0 : 0 < √(n : ℝ) := sqrt_pos.2 (by exact_mod_cast hn1)
  have hy0 : 0 < y := by linarith
  let q : ℕ → ℕ := fun i => ⌈y / (4 * i)⌉₊
  let S1 : ℕ → Finset Cf := fun i => (Cs (2 * n)).filter fun t => 2 * q i ≤ t.2.1 i
  let S2 : ℕ → Finset Cf := fun i => (Cs (2 * n)).filter fun t => 2 * q i ≤ t.2.2 i
  let K : Finset ℕ := (Icc 1 (2 * n)).filter fun i => (i : ℝ) ≤ y
  have hDy : ∀ t ∈ Cs (2 * n), ∀ k ∈ Icc 1 t.1, k ∈ K := by
    intro t ht k hk
    obtain ⟨-, b⟩ := mem_Cs.1 ht
    obtain ⟨k1, k2⟩ := mem_Icc.1 hk
    have h1 : k ^ 2 ≤ 2 * n := by
      have := Nat.pow_le_pow_left k2 2
      simp only [size] at b; omega
    refine mem_filter.2 ⟨mem_Icc.2 ⟨k1, by nlinarith⟩, ?_⟩
    have h2 : (k : ℝ) ^ 2 ≤ 2 * n := by exact_mod_cast h1
    have h3 : (n : ℝ) = √(n : ℝ) ^ 2 := (sq_sqrt (Nat.cast_nonneg _)).symm
    refine le_trans ?_ hy
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← h3]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have hsub : Cs (2 * n) \ Gd (2 * n) y ⊆ K.biUnion fun i => S1 i ∪ S2 i := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_sdiff.1 ht
    have h3 : ∃ k, y < ((k * t.2.1 k : ℕ) : ℝ) ∨ y < ((k * t.2.2 k : ℕ) : ℝ) := by
      by_contra hcon
      push Not at hcon
      exact h2 (mem_Gd.2 ⟨h1, hcon⟩)
    obtain ⟨k, hk⟩ := h3
    obtain ⟨a, -⟩ := mem_Cs.1 h1
    have pos : ∀ m : ℕ →₀ ℕ, m.support ⊆ Icc 1 t.1 → y < ((k * m k : ℕ) : ℝ) → k ∈ Icc 1 t.1 := by
      intro m hm hlt
      by_contra hc
      rw [zero_of_supp hm hc, mul_zero, Nat.cast_zero] at hlt; linarith
    have hkD : k ∈ Icc 1 t.1 := hk.elim (pos _ a.1) (pos _ a.2)
    have hkK := hDy t h1 k hkD
    have k1 := (mem_Icc.1 hkD).1
    refine mem_biUnion.2 ⟨k, hkK, mem_union.2 ?_⟩
    rcases hk with hk | hk
    · exact Or.inl (mem_filter.2 ⟨h1, (ceil_half k1 (mem_filter.1 hkK).2 hk).1⟩)
    · exact Or.inr (mem_filter.2 ⟨h1, (ceil_half k1 (mem_filter.1 hkK).2 hk).1⟩)
  have one : ∀ i ∈ K, (p (2 * (n - i * q i)) : ℝ) ≤ (2 * n + 2) * (2 * exp (-(c / 4 * y / √n)) * A n) ∨
      n < i * q i := by
    intro i hi
    refine (le_or_gt (i * q i) n).imp (fun hq => ?_) id
    have i1 := (mem_Icc.1 (mem_filter.1 hi).1).1
    have i1R : (1 : ℝ) ≤ i := by exact_mod_cast i1
    have h1 : (p (2 * (n - i * q i)) : ℝ) ≤ (2 * n + 2) * A (n - i * q i) := by
      have h0 := (Nat.cast_le (α := ℝ)).2 (p_le (n - i * q i))
      push_cast at h0
      refine h0.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have : ((n - i * q i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
      linarith
    refine h1.trans (mul_le_mul_of_nonneg_left ((hn _ hq).trans ?_) (by positivity))
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
    refine div_le_div_of_nonneg_right ?_ hn0.le
    have h2 : y / (4 * i) ≤ q i := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h2
    push_cast
    have := mul_le_mul_of_nonneg_left h2 hc.le
    linarith
  have emp : ∀ i, 1 ≤ i → n < i * q i → S1 i = ∅ ∧ S2 i = ∅ := by
    intro i i1 hq
    have key : ∀ (t : Cf), t ∈ Cs (2 * n) → ∀ r, i * r ≤ mom i t.2.1 + mom i t.2.2 → ¬ 2 * q i ≤ r := by
      intro t ht r hr h2
      obtain ⟨a1, a2⟩ := mem_Cs.1 ht
      have h3 := mom_le_size a1 i
      have h5 := Nat.mul_le_mul_left i h2
      have h6 : i * (2 * q i) = 2 * (i * q i) := by ring
      omega
    have sg : ∀ m : ℕ →₀ ℕ, i * m i ≤ mom i m := fun m =>
      single_le_sum (f := fun k => k * m k) (fun _ _ => Nat.zero_le _) (mem_Icc.2 ⟨i1, le_rfl⟩)
    exact ⟨filter_eq_empty_iff.2 fun t ht => key t ht _ ((sg _).trans (Nat.le_add_right _ _)),
      filter_eq_empty_iff.2 fun t ht => key t ht _ ((sg _).trans (Nat.le_add_left _ _))⟩
  have two : ∀ i ∈ K, ((S1 i ∪ S2 i).card : ℝ) ≤ 2 * ((2 * n + 2) * (2 * exp (-(c / 4 * y / √n)) * A n)) := by
    intro i hi
    have i1 := (mem_Icc.1 (mem_filter.1 hi).1).1
    have i1R : (1 : ℝ) ≤ i := by exact_mod_cast i1
    have q1 : 1 ≤ q i := Nat.ceil_pos.2 (by positivity)
    rcases one i hi with h1 | h1
    · have a1 : ((S1 i).card : ℝ) ≤ p (2 * (n - i * q i)) := by exact_mod_cast remove_m_all i1 q1
      have a2 : ((S2 i).card : ℝ) ≤ p (2 * (n - i * q i)) := by exact_mod_cast remove_g_all i1 q1
      have a3 : ((S1 i ∪ S2 i).card : ℝ) ≤ (S1 i).card + (S2 i).card := by
        exact_mod_cast card_union_le _ _
      linarith
    · rw [(emp i i1 h1).1, (emp i i1 h1).2, empty_union, card_empty, Nat.cast_zero]; positivity
  have h1 : ((Cs (2 * n) \ Gd (2 * n) y).card : ℝ) ≤ ∑ i ∈ K, ((S1 i ∪ S2 i).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine h1.trans ((sum_le_sum two).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hK : (K.card : ℝ) ≤ 2 * n := by
    have := card_filter_le (Icc 1 (2 * n)) (fun i : ℕ => (i : ℝ) ≤ y)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact_mod_cast this
  set X := exp (-(c / 4 * y / √n)) * (A n : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  calc (K.card : ℝ) * (2 * ((2 * n + 2) * (2 * exp (-(c / 4 * y / √n)) * A n)))
      = K.card * (2 * ((2 * n + 2) * (2 * X))) := by rw [hX]; ring
    _ ≤ (4 * n + 4) * (2 * ((2 * n + 2) * (2 * X))) / 2 := by
        have : (0 : ℝ) ≤ (2 * ((2 * n + 2) * (2 * X))) := by positivity
        nlinarith
    _ ≤ (4 * n + 4) * ((4 * n + 4) * X) := by
        have : (0 : ℝ) ≤ (4 * n + 4) * ((4 * n + 4) * X) := by positivity
        linarith
    _ = _ := by rw [hX]; ring

/-- Large scales are rarely out of range. -/
theorem large_scale : ∀ᶠ n : ℕ in atTop, ∀ h : ℕ → ℝ,
    (∀ j : ℕ, n < j ^ 5 → ((j : ℝ) ^ (1 / 16 : ℝ)) ^ 14 * √n ≤ h j) →
    ∀ S ⊆ Cs (2 * n), (∀ t ∈ S, ∃ j ∈ Icc 1 (2 * n), n < j ^ 5 ∧ h j < Tm j t) →
      (S.card : ℝ) ≤ A n / 8 := by
  classical
  obtain ⟨c, hc, hb⟩ := bad_count
  set b := min c (1 / 2) with hbdef
  have hb0 : 0 < b := lt_min hc (by norm_num)
  have hv : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 80 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun v : ℝ => v ^ 160 * exp (-(b * v))) atTop (nhds 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 160 b hb0
    refine this.congr fun v => ?_
    rw [neg_mul]; norm_cast
  have hlim := (hexp.comp hv).eventually_le_const (show (0 : ℝ) < 1 / 2048 by norm_num)
  filter_upwards [hb, hlim, hv.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hbn hl hv2 hn1
    h hh S hS hSj
  set v := (n : ℝ) ^ (1 / 80 : ℝ) with hvdef
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hv80 : v ^ 80 = n := by
    rw [hvdef, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have hn0 : 0 < √(n : ℝ) := sqrt_pos.2 (by linarith)
  have hsq : √(n : ℝ) ^ 2 = n := sq_sqrt (by linarith)
  set y := v * √(n : ℝ) with hy
  have hy0 : 0 < y := by positivity
  have hbad := hbn y (by rw [hy]; exact mul_le_mul_of_nonneg_right hv2 hn0.le)
  have e1 : c * y / √(n : ℝ) = c * v := by rw [hy]; field_simp
  rw [e1] at hbad
  have small : (n : ℝ) ^ 2 * exp (-(b * v)) ≤ 1 / 2048 := by
    have : (n : ℝ) ^ 2 = v ^ 160 := by rw [← hv80, ← pow_mul]
    rw [this]; exact hl
  have hA : (0 : ℝ) ≤ A n := Nat.cast_nonneg _
  have hn4 : (4 * (n : ℝ) + 4) * (4 * n + 4) ≤ 64 * n ^ 2 := by set_option maxRecDepth 4000 in nlinarith
  have hsub : S ⊆ (Cs (2 * n) \ Gd (2 * n) y) ∪
      ((Icc 1 (2 * n)).filter fun j => n < j ^ 5).biUnion fun j =>
        (Gd (2 * n) y).filter fun t => ((j : ℝ) ^ (1 / 16 : ℝ)) ^ 14 * √n < Tm j t := by
    intro t ht
    by_cases hG : t ∈ Gd (2 * n) y
    · obtain ⟨j, j1, j2, j3⟩ := hSj t ht
      exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_filter.2 ⟨j1, j2⟩,
        mem_filter.2 ⟨hG, (hh j j2).trans_lt j3⟩⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨hS ht, hG⟩)
  have one : ∀ j ∈ (Icc 1 (2 * n)).filter fun j => n < j ^ 5,
      (((Gd (2 * n) y).filter fun t => ((j : ℝ) ^ (1 / 16 : ℝ)) ^ 14 * √n < Tm j t).card : ℝ) ≤
        exp (-(b * v)) * ((2 * n + 2) * A n) := by
    intro j hj
    obtain ⟨j1, j2⟩ := mem_filter.1 hj
    have j1 := (mem_Icc.1 j1).1
    have j1R : (1 : ℝ) ≤ j := by exact_mod_cast j1
    set u := (j : ℝ) ^ (1 / 16 : ℝ) with hu
    have hu0 : 0 < u := by positivity
    have hu16 : u ^ 16 = j := by
      rw [hu, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have huv : v ≤ u := by
      refine le_of_pow_le_pow_left₀ (n := 80) (by norm_num) hu0.le ?_
      rw [hv80, show (80 : ℕ) = 16 * 5 by norm_num, pow_mul, hu16]
      exact_mod_cast j2.le
    have h1 := tail_j (N := 2 * n) (j := j) (h := u ^ 14 * √n) j1 hy0 (by positivity)
    refine h1.trans (mul_le_mul (exp_le_exp.2 (neg_le_neg ?_)) (by exact_mod_cast p_le n)
      (Nat.cast_nonneg _) (exp_pos _).le)
    have e2 : (u ^ 14 * √(n : ℝ)) ^ 2 / (2 * j * y ^ 2) = u ^ 12 / (2 * v ^ 2) := by
      rw [hy, ← hu16]; field_simp
    rw [e2, le_div_iff₀ (by positivity)]
    have h2 : v ^ 12 ≤ u ^ 12 := pow_le_pow_left₀ (by linarith) huv 12
    have h3 : b * v * (2 * v ^ 2) ≤ v ^ 3 := by
      have : b ≤ 1 / 2 := min_le_right _ _
      have h4 : (0 : ℝ) ≤ v ^ 3 := by positivity
      set_option maxRecDepth 4000 in
      nlinarith
    have h4 : v ^ 3 ≤ v ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have h1 : (S.card : ℝ) ≤ ((Cs (2 * n) \ Gd (2 * n) y).card : ℝ) +
      ∑ j ∈ (Icc 1 (2 * n)).filter fun j => n < j ^ 5,
        (((Gd (2 * n) y).filter fun t => ((j : ℝ) ^ (1 / 16 : ℝ)) ^ 14 * √n < Tm j t).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have h2 := sum_le_sum one
  rw [sum_const, nsmul_eq_mul] at h2
  have hK : (((Icc 1 (2 * n)).filter fun j => n < j ^ 5).card : ℝ) ≤ 4 * n + 4 := by
    have := card_filter_le (Icc 1 (2 * n)) (fun j => n < j ^ 5)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    have : (((Icc 1 (2 * n)).filter fun j => n < j ^ 5).card : ℝ) ≤ (2 * n : ℕ) := by
      exact_mod_cast this
    push_cast at this; linarith
  have hcb : exp (-(c * v)) ≤ exp (-(b * v)) :=
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)))
  set Z := exp (-(b * v)) with hZ
  have hZ0 : 0 < Z := exp_pos _
  have b1 : ((Cs (2 * n) \ Gd (2 * n) y).card : ℝ) ≤ 64 * (n ^ 2 * Z) * A n := by
    refine hbad.trans ?_
    calc (4 * (n : ℝ) + 4) * ((4 * n + 4) * exp (-(c * v)) * A n)
        ≤ (4 * (n : ℝ) + 4) * ((4 * n + 4) * Z * A n) := by gcongr
      _ = ((4 * (n : ℝ) + 4) * (4 * n + 4)) * (Z * A n) := by ring
      _ ≤ (64 * n ^ 2) * (Z * A n) := mul_le_mul_of_nonneg_right hn4 (by positivity)
      _ = _ := by ring
  have b2 : (((Icc 1 (2 * n)).filter fun j => n < j ^ 5).card : ℝ) * (Z * ((2 * n + 2) * A n)) ≤
      64 * (n ^ 2 * Z) * A n := by
    calc _ ≤ (4 * (n : ℝ) + 4) * (Z * ((4 * n + 4) * A n)) := by
          gcongr <;> linarith
      _ = ((4 * (n : ℝ) + 4) * (4 * n + 4)) * (Z * A n) := by ring
      _ ≤ (64 * n ^ 2) * (Z * A n) := mul_le_mul_of_nonneg_right hn4 (by positivity)
      _ = _ := by ring
  have b3 := mul_le_mul_of_nonneg_right small hA
  linarith

end Forcibly
