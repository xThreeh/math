import ForciblyConnectedOrder.Balance

/-!
# The small scales

`hh n j = j ^ (7/8) * √n` is the size allowed to the difference at scale `j`. For `j ^ 5 ≤ n`, few
graphical partitions exceed it at `j` and not at `2 j`.
-/

open Finset Real Filter

namespace Forcibly

noncomputable def hh (n j : ℕ) : ℝ := ((j : ℝ) ^ (1 / 16 : ℝ)) ^ 14 * √n

theorem w_pow (j : ℕ) : ((j : ℝ) ^ (1 / 16 : ℝ)) ^ 16 = j := by
  rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _)]; norm_num

theorem hh_two (n j : ℕ) : hh n (2 * j) ≤ 46 / 25 * hh n j := by
  unfold hh
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, show 14 * 8 = 16 * 7 by norm_num, pow_mul, pow_mul, w_pow,
    w_pow]
  push_cast
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem scales : ∃ j0 : ℕ, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j0 ≤ j → j ^ 5 ≤ n →
    (((U n).filter fun t => 2 * j ≤ t.1 ∧ hh n j < Tm j t ∧ Tm (2 * j) t ≤ hh n (2 * j)).card : ℝ)
      ≤ A n * ((j : ℝ) ^ 2)⁻¹ := by
  classical
  obtain ⟨c, hc, hg⟩ := good_g
  obtain ⟨C, hC, hadd⟩ := A_add_le
  have hw : Tendsto (fun j : ℕ => (j : ℝ) ^ (1 / 16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have lim : ∀ (k : ℕ) (b : ℝ), 0 < b →
      Tendsto (fun v : ℝ => v ^ k * exp (-(b * v))) atTop (nhds 0) := by
    intro k b hb
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k b hb
    refine this.congr fun v => ?_
    rw [neg_mul, rpow_natCast]
  set K : ℝ := 72 + 13 * C with hK
  have l1 := hw.eventually ((lim 48 c hc).eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num))
  have l2 := hw.eventually ((lim 64 (1 / 40000) (by norm_num)).eventually_le_const
    (show (0 : ℝ) < 1 / (32 * exp 8) by positivity))
  obtain ⟨j0, h0⟩ := eventually_atTop.1 (l1.and (l2.and
    ((hw.eventually_ge_atTop (40000 * K)).and (hw.eventually_ge_atTop 2))))
  refine ⟨j0, ?_⟩
  filter_upwards [hg, hadd] with n hgn hAn j hj hjn
  obtain ⟨m1, m2, m3, m4⟩ := h0 j hj
  have hj16 := w_pow j
  unfold hh
  have hh2 := hh_two n j
  unfold hh at hh2
  set u : ℝ := (j : ℝ) ^ (1 / 16 : ℝ) with hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hjR : (4 : ℝ) ≤ j := by
    rw [← hj16]
    calc (4 : ℝ) ≤ 2 ^ 16 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) m4 16
  have hj4 : 4 ≤ j := by exact_mod_cast hjR
  set S := √(n : ℝ) with hS
  have hSn : S ^ 2 = n := sq_sqrt (Nat.cast_nonneg _)
  have hSu : u ^ 40 ≤ S := by
    refine le_sqrt_of_sq_le ?_
    rw [← pow_mul, show 40 * 2 = 16 * 5 by norm_num, pow_mul, hj16]
    exact_mod_cast hjn
  have hS1 : 1 ≤ S := (one_le_pow₀ hu1).trans hSu
  have hS0 : 0 < S := by linarith
  -- parameters
  set Y : ℕ := ⌊4 * u ^ 17 * S⌋₊ with hY
  have hYle : (Y : ℝ) ≤ 4 * u ^ 17 * S := Nat.floor_le (by positivity)
  have hY1 : (1 : ℝ) ≤ Y := by
    have : 1 ≤ Y := Nat.le_floor (by
      push_cast
      set_option maxRecDepth 4000 in
      nlinarith [mul_le_mul (one_le_pow₀ hu1 (n := 17)) hS1 zero_le_one (by positivity)])
    exact_mod_cast this
  set s : ℕ := ⌈u ^ 8⌉₊ with hs
  have hs1 : 1 ≤ s := Nat.ceil_pos.2 (by positivity)
  have hsge : u ^ 8 ≤ s := Nat.le_ceil _
  have hsle : (s : ℝ) ≤ 2 * u ^ 8 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ u ^ 8 by positivity)
    have h2 : 1 ≤ u ^ 8 := one_le_pow₀ hu1
    linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  set q : ℕ := ⌈3 * (Y : ℝ) / s⌉₊ with hq
  have hq1 : 3 * Y ≤ s * q := by
    have h1 : 3 * (Y : ℝ) / s ≤ q := Nat.le_ceil _
    rw [div_le_iff₀ hs0] at h1
    have : (3 : ℝ) * Y ≤ s * q := by linarith
    exact_mod_cast this
  have hq2 : (q : ℝ) ≤ 13 * u ^ 9 * S := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 3 * (Y : ℝ) / s by positivity)
    have h2 : 3 * (Y : ℝ) / s ≤ 12 * u ^ 9 * S := by
      rw [div_le_iff₀ hs0]
      calc 3 * (Y : ℝ) ≤ 3 * (4 * u ^ 17 * S) := by linarith
        _ = 12 * u ^ 9 * S * u ^ 8 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsge (by positivity)
    have h3 : 1 ≤ u ^ 9 * S := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hS1
    change (q : ℝ) < _ at h1
    linarith
  have hA0 : (0 : ℝ) ≤ A n := Nat.cast_nonneg _
  have hh3 : (j : ℝ) ^ 3 ≤ 2 * (u ^ 14 * S / 25) := by
    have h1 : (j : ℝ) ^ 3 = u ^ 48 := by rw [← hj16, ← pow_mul]
    have h2 : u ^ 14 * u ^ 40 ≤ u ^ 14 * S := mul_le_mul_of_nonneg_left hSu (by positivity)
    have h3 : (2 : ℝ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) m4 6
    have h4 : 2 ^ 6 * u ^ 48 ≤ u ^ 6 * u ^ 48 := mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : u ^ 14 * u ^ 40 = u ^ 6 * u ^ 48 := by ring
    have h6 : 0 < u ^ 48 := by positivity
    rw [h1]; linarith
  have main := one_scale (n := n) (h := u ^ 14 * S) hj4 hh3 hs1 hq1
  -- the first event
  have g1 := hgn (2 * j) (u * S) (by omega) (by
    push_cast
    calc (2 : ℝ) * j = 2 * u ^ 16 := by rw [hj16]
      _ ≤ u * u ^ 40 := by
        have : (1 : ℝ) ≤ u ^ 24 := one_le_pow₀ hu1
        have h2 : 2 * u ^ 16 ≤ u * u ^ 16 := mul_le_mul_of_nonneg_right m4 (by positivity)
        have h3 : u * u ^ 16 * 1 ≤ u * u ^ 16 * u ^ 24 := mul_le_mul_of_nonneg_left this (by positivity)
        calc _ ≤ u * u ^ 16 * 1 := by linarith
          _ ≤ _ := h3
          _ = _ := by ring
      _ ≤ u * S := mul_le_mul_of_nonneg_left hSu hu0.le)
  have e1 : c * (u * S) / S = c * u := by field_simp
  rw [e1] at g1
  have hsub : ((U n).filter fun t => 2 * j ≤ t.1 ∧ u ^ 14 * S < Tm j t ∧
      Tm (2 * j) t ≤ (((2 * j : ℕ) : ℝ) ^ (1 / 16 : ℝ)) ^ 14 * S) ⊆
      ((U n).filter fun t => ((2 * j : ℕ) : ℝ) * (u * S) < mom (2 * j) t.2.2) ∪
      ((U n).filter fun t => 2 * j ≤ t.1 ∧ u ^ 14 * S < Tm j t ∧
        Tm (2 * j) t ≤ 46 / 25 * (u ^ 14 * S) ∧ mom (2 * j) t.2.1 ≤ Y ∧ mom (2 * j) t.2.2 ≤ Y) := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 ht
    rw [mem_union, mem_filter, mem_filter]
    by_cases hc : ((2 * j : ℕ) : ℝ) * (u * S) < mom (2 * j) t.2.2
    · exact Or.inl ⟨h1, hc⟩
    · have h5 := h4.trans hh2
      push Not at hc
      have h6 : ((2 * j : ℕ) : ℝ) * (u * S) = 2 * (u ^ 17 * S) := by
        push_cast; rw [← hj16]; ring
      rw [h6] at hc
      have h7 : u ^ 14 * S ≤ u ^ 17 * S :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) hS0.le
      have h8 : 0 ≤ u ^ 17 * S := by positivity
      refine Or.inr ⟨h1, h2, h3, h5, Nat.le_floor ?_, Nat.le_floor ?_⟩
      · unfold Tm at h5; linarith
      · linarith
  have cnt1 := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at cnt1 g1 main
  -- numeric bounds
  have hj2 : ((j : ℝ) ^ 2)⁻¹ = (u ^ 32)⁻¹ := by rw [← hj16, ← pow_mul]
  have n1 : 2 * (2 * (j : ℝ)) * exp (-(c * u)) ≤ (u ^ 32)⁻¹ / 2 := by
    have h7 : 0 < u ^ 32 := by positivity
    have h8 : (u ^ 32)⁻¹ * u ^ 32 = 1 := inv_mul_cancel₀ h7.ne'
    refine le_of_mul_le_mul_right ?_ h7
    calc _ = 4 * (u ^ 48 * exp (-(c * u))) := by rw [← hj16]; ring
      _ ≤ 1 / 2 := by linarith
      _ = _ := by rw [div_mul_eq_mul_div, h8]
  have n2 : (2 : ℝ) ^ ((Nat.log 2 (2 * j) + 1) * (2 * s)) ≤ exp (72 * u ^ 9) := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 (2 * j) + 1) ≤ exp (18 * u) := by
      have h2 : 2 ^ Nat.log 2 (2 * j) ≤ 2 * j := Nat.pow_log_le_self 2 (by omega)
      have h3 : (2 : ℝ) ^ Nat.log 2 (2 * j) ≤ 2 * j := by exact_mod_cast h2
      have h4 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      have h5 : u ≤ exp u := by linarith [add_one_le_exp u]
      have h6 : u ^ 16 ≤ exp u ^ 16 := pow_le_pow_left₀ hu0.le h5 16
      calc (2 : ℝ) ^ (Nat.log 2 (2 * j) + 1) = 2 ^ Nat.log 2 (2 * j) * 2 := pow_succ _ _
        _ ≤ 2 * 2 * u ^ 16 := by rw [hj16]; linarith
        _ ≤ exp 1 * exp 1 * exp u ^ 16 := by gcongr
        _ = exp (2 + 16 * u) := by
            rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
        _ ≤ exp (18 * u) := exp_le_exp.2 (by linarith)
    rw [pow_mul]
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
    rw [← exp_nat_mul]
    refine exp_le_exp.2 ?_
    push_cast
    calc 2 * (s : ℝ) * (18 * u) ≤ 2 * (2 * u ^ 8) * (18 * u) := by gcongr
      _ = 72 * u ^ 9 := by ring
  have n3 : (A (n + q) : ℝ) ≤ exp (13 * C * u ^ 9) * A n := by
    refine (hAn q).trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hA0)
    rw [div_le_iff₀ hS0]
    calc C * (q : ℝ) ≤ C * (13 * u ^ 9 * S) := mul_le_mul_of_nonneg_left hq2 hC.le
      _ = _ := by ring
  have n4 : th j Y (u ^ 14 * S / 25) ≤ 8 * u ^ 32 * exp 8 * exp (-(u ^ 10 / 20000)) := by
    unfold th
    have h1 : (j : ℝ) ^ 2 = u ^ 32 := by rw [← hj16, ← pow_mul]
    rw [h1]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have h2 : (Y : ℝ) ^ 2 ≤ (4 * u ^ 17 * S) ^ 2 := pow_le_pow_left₀ (by linarith) hYle 2
    have h3 : u ^ 16 / 2 ≤ (j : ℝ) - 1 := by rw [hj16]; linarith
    calc u ^ 10 / 20000 * (Y : ℝ) ^ 2 ≤ u ^ 10 / 20000 * (4 * u ^ 17 * S) ^ 2 := by gcongr
      _ = (u ^ 14 * S / 25) ^ 2 * (u ^ 16 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have n5 : 2 * (8 * u ^ 32 * exp 8 * exp (-(u ^ 10 / 20000))) *
      (exp (72 * u ^ 9) * exp (13 * C * u ^ 9)) ≤ (u ^ 32)⁻¹ / 2 := by
    have h1 : exp (-(u ^ 10 / 20000)) * (exp (72 * u ^ 9) * exp (13 * C * u ^ 9)) ≤
        exp (-(1 / 40000 * u)) := by
      rw [← exp_add, ← exp_add]
      refine exp_le_exp.2 ?_
      have h2 : 40000 * K * u ^ 9 ≤ u * u ^ 9 := mul_le_mul_of_nonneg_right m3 (by positivity)
      have h3 : u ≤ u ^ 10 := le_self_pow₀ hu1 (by norm_num)
      have h4 : u * u ^ 9 = u ^ 10 := by ring
      have h5 : K * u ^ 9 = 72 * u ^ 9 + 13 * C * u ^ 9 := by rw [hK]; ring
      linarith
    have h6 : u ^ 64 * exp (-(1 / 40000 * u)) * (32 * exp 8) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at m2
    have h7 : 0 < u ^ 32 := by positivity
    have h8 : (u ^ 32)⁻¹ * u ^ 32 = 1 := inv_mul_cancel₀ h7.ne'
    refine le_of_mul_le_mul_right ?_ h7
    calc _ = 16 * u ^ 64 * exp 8 * (exp (-(u ^ 10 / 20000)) *
          (exp (72 * u ^ 9) * exp (13 * C * u ^ 9))) := by ring
      _ ≤ 16 * u ^ 64 * exp 8 * exp (-(1 / 40000 * u)) := by gcongr
      _ ≤ 1 / 2 := by linarith
      _ = _ := by rw [div_mul_eq_mul_div, h8]
  have main2 : 2 * th j Y (u ^ 14 * S / 25) *
      (2 ^ ((Nat.log 2 (2 * j) + 1) * (2 * s)) * A (n + q)) ≤ (u ^ 32)⁻¹ / 2 * A n := by
    have hth : 0 ≤ th j Y (u ^ 14 * S / 25) := by unfold th; positivity
    calc _ ≤ 2 * (8 * u ^ 32 * exp 8 * exp (-(u ^ 10 / 20000))) *
          (exp (72 * u ^ 9) * (exp (13 * C * u ^ 9) * A n)) := by gcongr
      _ = 2 * (8 * u ^ 32 * exp 8 * exp (-(u ^ 10 / 20000))) *
          (exp (72 * u ^ 9) * exp (13 * C * u ^ 9)) * A n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right n5 hA0
  have g2 := mul_le_mul_of_nonneg_right n1 hA0
  rw [hj2]
  push_cast
  linarith

end Forcibly
