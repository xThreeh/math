import ForciblyConnectedOrder.Configs
import ForciblyConnectedOrder.Counting

/-!
# Partitions into small parts are balanced

Among the partitions of `M` into parts at most `2 j`, the parts at most `j` carry a share of the
total close to one half, with a Gaussian bound for the exceptions. The proof only compares volumes.
-/

open Finset Real

namespace Forcibly

/-- Partitions of `M` into parts at most `L`. -/
noncomputable def PM (L M : ℕ) : Finset (ℕ →₀ ℕ) := (cnt (Icc 1 L) M).filter fun m => mom L m = M

theorem mem_PM {L M : ℕ} {m : ℕ →₀ ℕ} : m ∈ PM L M ↔ m.support ⊆ Icc 1 L ∧ mom L m = M := by
  rw [PM, mem_filter, mem_cnt fun k hk => (mem_Icc.1 hk).1]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

theorem mom_split {L : ℕ} (hL : 1 ≤ L) (m : ℕ →₀ ℕ) : mom L m = m 1 + ∑ k ∈ Icc 2 L, k * m k := by
  have : Icc 1 L = insert 1 (Icc 2 L) := by ext x; simp only [mem_Icc, mem_insert]; omega
  rw [mom, this, sum_insert (by simp), one_mul]

theorem cnt_le_PM {L : ℕ} (hL : 1 ≤ L) (M : ℕ) : (cnt (Icc 2 L) M).card ≤ (PM L M).card := by
  have h2 : ∀ k ∈ Icc 2 L, 1 ≤ k := fun k hk => by have := (mem_Icc.1 hk).1; omega
  have h0 : ∀ m ∈ cnt (Icc 2 L) M, m 1 = 0 := by
    intro m hm
    by_contra h
    have := ((mem_cnt h2).1 hm).1 (Finsupp.mem_support_iff.2 h)
    simp at this
  refine card_le_card_of_injOn
    (fun m => m + Finsupp.single 1 (M - ∑ k ∈ Icc 2 L, k * m k)) ?_ ?_
  · intro m hm
    obtain ⟨a, b⟩ := (mem_cnt h2).1 hm
    refine mem_PM.2 ⟨Finsupp.support_add.trans (union_subset (a.trans ?_) ?_), ?_⟩
    · exact Icc_subset_Icc (by omega) le_rfl
    · exact Finsupp.support_single_subset.trans
        (singleton_subset_iff.2 (mem_Icc.2 ⟨le_rfl, hL⟩))
    · rw [mom_add, mom_single _ le_rfl hL, mom_split hL, h0 m hm]; omega
  · intro m hm m' hm' h
    ext k
    have := DFunLike.congr_fun h k
    simp only [Finsupp.add_apply] at this
    by_cases hk : k = 1
    · rw [hk, h0 m hm, h0 m' hm']
    · rwa [Finsupp.single_eq_of_ne hk, Finsupp.single_eq_of_ne hk, add_zero, add_zero] at this

theorem split_count {j M : ℕ} (hj : 1 ≤ j) (Q : ℕ → Prop) [DecidablePred Q] :
    ((PM (2 * j) M).filter fun m => Q (mom j m)).card ≤
      ∑ a ∈ (range (M + 1)).filter Q,
        (cnt (Icc 2 j) a).card * (cnt (Ioo j (2 * j)) (M - a)).card := by
  have h2 : ∀ k ∈ Icc 2 j, 1 ≤ k := fun k hk => by have := (mem_Icc.1 hk).1; omega
  have h3 : ∀ k ∈ Ioo j (2 * j), 1 ≤ k := fun k hk => by have := (mem_Ioo.1 hk).1; omega
  have hsp : ∀ m : ℕ →₀ ℕ, mom (2 * j) m =
      mom j m + (∑ k ∈ Ioo j (2 * j), k * m k + 2 * j * m (2 * j)) := by
    intro m
    have e1 : Icc 1 (2 * j) = Icc 1 j ∪ insert (2 * j) (Ioo j (2 * j)) := by
      ext x; simp only [mem_Icc, mem_union, mem_insert, mem_Ioo]; omega
    rw [mom, e1, sum_union, sum_insert (by simp), mom, add_comm (2 * j * _)]
    rw [disjoint_left]; intro x; simp only [mem_Icc, mem_insert, mem_Ioo]; omega
  have hf : ∀ (s : Finset ℕ) (m : ℕ →₀ ℕ),
      ∑ k ∈ s, k * (m.filter (· ∈ s)) k = ∑ k ∈ s, k * m k := fun s m =>
    sum_congr rfl fun k hk => by rw [Finsupp.filter_apply_pos _ _ hk]
  have : ∑ a ∈ (range (M + 1)).filter Q,
        (cnt (Icc 2 j) a).card * (cnt (Ioo j (2 * j)) (M - a)).card =
      (((range (M + 1)).filter Q).sigma fun a =>
        cnt (Icc 2 j) a ×ˢ cnt (Ioo j (2 * j)) (M - a)).card := by
    rw [card_sigma]; exact sum_congr rfl fun a _ => (card_product _ _).symm
  rw [this]
  refine card_le_card_of_injOn (fun m => (⟨mom j m, (m.filter (· ∈ Icc 2 j),
    m.filter (· ∈ Ioo j (2 * j)))⟩ : Σ _ : ℕ, (ℕ →₀ ℕ) × (ℕ →₀ ℕ))) ?_ ?_
  · intro m hm
    obtain ⟨a, b⟩ := mem_filter.1 hm
    obtain ⟨-, c⟩ := mem_PM.1 a
    rw [hsp] at c
    have d := mom_split hj m
    refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_range.2 (by dsimp only; omega), b⟩,
      mem_product.2 ⟨(mem_cnt h2).2 ⟨?_, ?_⟩, (mem_cnt h3).2 ⟨?_, ?_⟩⟩⟩
    · intro k hk; rw [Finsupp.support_filter] at hk; exact (mem_filter.1 hk).2
    · dsimp only; rw [hf]; omega
    · intro k hk; rw [Finsupp.support_filter] at hk; exact (mem_filter.1 hk).2
    · dsimp only; rw [hf]; omega
  · intro m hm m' hm' h
    obtain ⟨a, b⟩ := mem_PM.1 (mem_filter.1 hm).1
    obtain ⟨a', b'⟩ := mem_PM.1 (mem_filter.1 hm').1
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    have s2 := (hf (Icc 2 j) m).symm.trans
      ((show _ = ∑ k ∈ Icc 2 j, k * (m'.filter (· ∈ Icc 2 j)) k by rw [e2]).trans (hf (Icc 2 j) m'))
    have s3 := (hf (Ioo j (2 * j)) m).symm.trans
      ((show _ = ∑ k ∈ Ioo j (2 * j), k * (m'.filter (· ∈ Ioo j (2 * j))) k by rw [e3]).trans
        (hf (Ioo j (2 * j)) m'))
    have c1 := mom_split hj m
    have c2 := mom_split hj m'
    rw [hsp] at b b'
    ext k
    by_cases k1 : k ∈ Icc 2 j
    · have := DFunLike.congr_fun e2 k
      rwa [Finsupp.filter_apply_pos _ _ k1, Finsupp.filter_apply_pos _ _ k1] at this
    by_cases k2 : k ∈ Ioo j (2 * j)
    · have := DFunLike.congr_fun e3 k
      rwa [Finsupp.filter_apply_pos _ _ k2, Finsupp.filter_apply_pos _ _ k2] at this
    by_cases k3 : k = 1
    · subst k3; omega
    by_cases k4 : k = 2 * j
    · subst k4
      have : 2 * j * m (2 * j) = 2 * j * m' (2 * j) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have k5 : k ∉ Icc 1 (2 * j) := by
      simp only [mem_Icc, mem_Ioo] at k1 k2 ⊢; omega
    rw [zero_of_supp a k5, zero_of_supp a' k5]

theorem prod_two (L : ℕ) : ∏ k ∈ Icc 2 L, (k : ℝ) = L.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | h
    · simp
    · rw [prod_Icc_succ_top (by omega), ih, Nat.factorial_succ]; push_cast; ring

theorem prod_mid {j : ℕ} (hj : 1 ≤ j) :
    (j.factorial : ℝ) * ∏ k ∈ Ioo j (2 * j), (k : ℝ) = (2 * j - 1).factorial := by
  rw [← prod_two, ← prod_two]
  rcases Nat.lt_or_ge j 2 with h | h
  · have : j = 1 := by omega
    subst this
    have : Ioo 1 (2 * 1) = ∅ := by ext x; simp only [mem_Ioo, notMem_empty, iff_false]; omega
    simp [this]
  have e : Icc 2 (2 * j - 1) = Icc 2 j ∪ Ioo j (2 * j) := by
    ext x; simp only [mem_Icc, mem_union, mem_Ioo]; omega
  rw [e, prod_union]
  rw [disjoint_left]; intro x; simp only [mem_Icc, mem_Ioo]; omega

set_option maxHeartbeats 1600000 in
theorem uniform {j M : ℕ} {δ : ℝ} (hj : 4 ≤ j) (hM : j ^ 3 ≤ M) (hδ : 0 ≤ δ) :
    (((PM (2 * j) M).filter fun m => δ ≤ |(mom j m : ℝ) - M / 2|).card : ℝ) ≤
      8 * j ^ 2 * exp 8 * exp (-(δ ^ 2 * (j - 1) / M ^ 2)) * (PM (2 * j) M).card := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  set j := d + 1 with hjd
  have hjR : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have hMR : (j : ℝ) ^ 3 ≤ M := by exact_mod_cast hM
  have hM0 : (64 : ℝ) ≤ M := by nlinarith [pow_le_pow_left₀ (by norm_num) hjR 3]
  have hdj : (d : ℝ) = j - 1 := by rw [hjd]; push_cast; ring
  set S : ℝ := M + 4 * j ^ 2 with hS
  have hS0 : 0 < S := by positivity
  set x : ℝ := δ ^ 2 * d / M ^ 2 with hx
  have h2 : ∀ k ∈ Icc 2 j, 1 ≤ k := fun k hk => by have := (mem_Icc.1 hk).1; omega
  have h2' : ∀ k ∈ Icc 2 (2 * j), 1 ≤ k := fun k hk => by have := (mem_Icc.1 hk).1; omega
  have h3 : ∀ k ∈ Ioo j (2 * j), 1 ≤ k := fun k hk => by have := (mem_Ioo.1 hk).1; omega
  have s1 : ∑ k ∈ Icc 2 j, (k : ℝ) ≤ 2 * j ^ 2 := by
    calc ∑ k ∈ Icc 2 j, (k : ℝ) ≤ ∑ k ∈ Icc 2 j, (j : ℝ) :=
          sum_le_sum fun k hk => by exact_mod_cast (mem_Icc.1 hk).2
      _ = d * j := by
          rw [sum_const, Nat.card_Icc, show j + 1 - 2 = d by omega, nsmul_eq_mul]
      _ ≤ _ := by rw [hdj]; nlinarith
  have s2 : ∑ k ∈ Ioo j (2 * j), (k : ℝ) ≤ 2 * j ^ 2 := by
    calc ∑ k ∈ Ioo j (2 * j), (k : ℝ) ≤ ∑ k ∈ Ioo j (2 * j), (2 * j : ℝ) :=
          sum_le_sum fun k hk => by exact_mod_cast (mem_Ioo.1 hk).2.le
      _ = d * (2 * j) := by
          rw [sum_const, Nat.card_Ioo, show 2 * j - j - 1 = d by omega, nsmul_eq_mul]
      _ ≤ _ := by rw [hdj]; nlinarith
  have c1 : (Icc 2 j).card = d := by rw [Nat.card_Icc]; omega
  have c2 : (Ioo j (2 * j)).card = d := by rw [Nat.card_Ioo]; omega
  have c3 : (Icc 2 (2 * j)).card = 2 * d + 1 := by rw [Nat.card_Icc]; omega
  set f : ℝ := (d.factorial : ℝ) with hf
  have hf0 : 0 < f := by positivity
  set R : ℝ := ((2 * j - 1).factorial : ℝ) with hR
  have hR0 : 0 < R := by positivity
  -- one value of the first half
  have one : ∀ a ∈ (range (M + 1)).filter (fun a : ℕ => δ ≤ |(a : ℝ) - M / 2|),
      ((cnt (Icc 2 j) a).card * (cnt (Ioo j (2 * j)) (M - a)).card : ℝ) * (f * f * R) ≤
        (S ^ 2 / 4) ^ d * exp (-x) := by
    intro a ha
    obtain ⟨a1, a2⟩ := mem_filter.1 ha
    have a3 : a ≤ M := Nat.lt_succ_iff.1 (mem_range.1 a1)
    have a3R : (a : ℝ) ≤ M := by exact_mod_cast a3
    have u1 := card_cnt_le h2 a
    have u2 := card_cnt_le h3 (M - a)
    rw [c1, prod_two] at u1
    rw [c2, Nat.cast_sub a3] at u2
    set X : ℝ := a + 2 * j ^ 2 with hX
    set Y : ℝ := M - a + 2 * j ^ 2 with hY
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by have : (0 : ℝ) ≤ 2 * j ^ 2 := by positivity
                           linarith
    have v1 := u1.trans (pow_le_pow_left₀ (by positivity) (show _ ≤ X by linarith) d)
    have v2 := u2.trans (pow_le_pow_left₀ (add_nonneg (by linarith) (sum_nonneg fun _ _ =>
      Nat.cast_nonneg _)) (show _ ≤ Y by linarith) d)
    have v3 := mul_le_mul v1 v2 (by positivity) (by positivity)
    rw [← mul_pow] at v3
    have w1 : X * Y ≤ S ^ 2 / 4 * (1 - 4 * δ ^ 2 / S ^ 2) := by
      have : δ ^ 2 ≤ ((a : ℝ) - M / 2) ^ 2 := by
        rw [← sq_abs ((a : ℝ) - M / 2)]; exact pow_le_pow_left₀ hδ a2 2
      have e : S ^ 2 / 4 * (1 - 4 * δ ^ 2 / S ^ 2) = S ^ 2 / 4 - δ ^ 2 := by field_simp
      rw [e, hX, hY, hS]; nlinarith
    have hS2 : S ≤ 2 * M := by
      have : 4 * (j : ℝ) ^ 2 ≤ j ^ 3 := by nlinarith [sq_nonneg (j : ℝ)]
      linarith
    have w2 : 1 - 4 * δ ^ 2 / S ^ 2 ≤ exp (-(δ ^ 2 / M ^ 2)) := by
      have h1 := add_one_le_exp (-(δ ^ 2 / (M : ℝ) ^ 2))
      have h2 : δ ^ 2 / (M : ℝ) ^ 2 ≤ 4 * δ ^ 2 / S ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : S ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ hS0.le hS2 2
        nlinarith [sq_nonneg δ]
      linarith
    have w3 : X * Y ≤ S ^ 2 / 4 * exp (-(δ ^ 2 / M ^ 2)) :=
      w1.trans (mul_le_mul_of_nonneg_left w2 (by positivity))
    have w4 := pow_le_pow_left₀ (mul_nonneg hX0 hY0) w3 d
    rw [mul_pow (S ^ 2 / 4), ← exp_nat_mul] at w4
    have e1 : (d : ℝ) * -(δ ^ 2 / M ^ 2) = -x := by rw [hx]; ring
    rw [e1] at w4
    refine le_trans (le_of_eq ?_) (v3.trans w4)
    rw [hR, ← prod_mid (by omega)]; ring
  have tot : (((PM (2 * j) M).filter fun m => δ ≤ |(mom j m : ℝ) - M / 2|).card : ℝ) *
      (f * f * R) ≤ (M + 1) * ((S ^ 2 / 4) ^ d * exp (-x)) := by
    have h1 := split_count (j := j) (M := M) (by omega) (fun a : ℕ => δ ≤ |(a : ℝ) - M / 2|)
    have h1' : (((PM (2 * j) M).filter fun m => δ ≤ |(mom j m : ℝ) - M / 2|).card : ℝ) ≤
        ∑ a ∈ (range (M + 1)).filter (fun a : ℕ => δ ≤ |(a : ℝ) - M / 2|),
          ((cnt (Icc 2 j) a).card * (cnt (Ioo j (2 * j)) (M - a)).card : ℝ) := by
      exact_mod_cast h1
    refine (mul_le_mul_of_nonneg_right h1' (by positivity)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum one).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := card_filter_le (range (M + 1)) (fun a : ℕ => δ ≤ |(a : ℝ) - M / 2|)
    rw [card_range] at this
    exact_mod_cast this
  have low : (M : ℝ) ^ (2 * d + 1) ≤ (PM (2 * j) M).card * (R * (2 * j).factorial) := by
    have h1 := le_card_cnt h2' M
    rw [c3, prod_two] at h1
    have h4 : ((cnt (Icc 2 (2 * j)) M).card : ℝ) ≤ (PM (2 * j) M).card := by
      exact_mod_cast cnt_le_PM (by omega) M
    have e : 2 * j - 1 = 2 * d + 1 := by omega
    rw [hR, e]
    exact h1.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  have cen : ((2 * j).factorial : ℝ) ≤ 4 ^ j * j ^ 2 * (f * f) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h1
    have h4 : ((2 * j).choose j : ℝ) ≤ 4 ^ j := by
      have := Nat.choose_le_two_pow (2 * j) j
      rw [pow_mul] at this
      exact_mod_cast this
    have e : (j.factorial : ℝ) = j * f := by rw [hjd, Nat.factorial_succ]; push_cast; ring
    have h5 : ((2 * j).choose j : ℝ) * j.factorial * j.factorial = (2 * j).factorial := by
      exact_mod_cast h1
    rw [← h5, e]
    calc ((2 * j).choose j : ℝ) * (j * f) * (j * f) = (2 * j).choose j * (j ^ 2 * (f * f)) := by ring
      _ ≤ 4 ^ j * (j ^ 2 * (f * f)) := by gcongr
      _ = _ := by ring
  have hSp : S ^ (2 * d) ≤ exp 8 * (M : ℝ) ^ (2 * d) := by
    have h1 : S ≤ M * exp (4 / j) := by
      have h4 := add_one_le_exp (4 / (j : ℝ))
      have h5 : 4 * (j : ℝ) ^ 2 ≤ M * (4 / j) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
      have := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ M by positivity)
      linarith
    have h4 := pow_le_pow_left₀ hS0.le h1 (2 * d)
    rw [mul_pow, ← exp_nat_mul] at h4
    refine h4.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (by positivity)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    push_cast; rw [hdj]; linarith
  set N : ℝ := (((PM (2 * j) M).filter fun m => δ ≤ |(mom j m : ℝ) - M / 2|).card : ℝ)
  set P : ℝ := ((PM (2 * j) M).card : ℝ)
  have hP : 0 ≤ P := Nat.cast_nonneg _
  have hpos : 0 < f * f * R * (M : ℝ) ^ (2 * d + 1) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have e0 : δ ^ 2 * ((j : ℝ) - 1) / M ^ 2 = x := by rw [hx, hdj]
  rw [e0]
  calc N * (f * f * R * (M : ℝ) ^ (2 * d + 1))
      = N * (f * f * R) * (M : ℝ) ^ (2 * d + 1) := by ring
    _ ≤ ((M + 1) * ((S ^ 2 / 4) ^ d * exp (-x))) * (P * (R * (2 * j).factorial)) :=
        mul_le_mul tot low (by positivity) (by positivity)
    _ ≤ ((2 * M) * ((S ^ 2 / 4) ^ d * exp (-x))) * (P * (R * (4 ^ j * j ^ 2 * (f * f)))) := by
        gcongr; linarith
    _ = 8 * j ^ 2 * M * S ^ (2 * d) * exp (-x) * P * (f * f * R) := by
        rw [div_pow, ← pow_mul, show (4 : ℝ) ^ j = 4 ^ d * 4 by rw [hjd, pow_succ]]
        field_simp; ring
    _ ≤ 8 * j ^ 2 * M * (exp 8 * (M : ℝ) ^ (2 * d)) * exp (-x) * P * (f * f * R) := by gcongr
    _ = _ := by ring

end Forcibly
