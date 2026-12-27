import ForciblyConnectedOrder.Estimates

/-!
# A lower bound for the partition numbers

If `a ≥ 1` and `N a(N) ≥ ∑ v a(N - k v)`, then `a(N) ≥ c exp(π √(2N/3)) / N ^ 30`. This is the
elementary method of Erdos: induction on `N`, with the power of `N` absorbing the second order terms.
-/

open Finset Real Filter Topology

namespace Forcibly

/-- `exp (π √(2N/3))`. -/
noncomputable def E (N : ℕ) : ℝ := exp (π * √(2 * N / 3))

/-- The saddle point `π / √(6N)`. -/
noncomputable def sad (N : ℕ) : ℝ := π / √(6 * N)

theorem sad_pos {N : ℕ} (hN : 1 ≤ N) : 0 < sad N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold sad; positivity

theorem sad_sq {N : ℕ} (hN : 1 ≤ N) : sad N ^ 2 * N = π ^ 2 / 6 := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sad, div_pow, sq_sqrt (by positivity)]
  field_simp

theorem exponent {N : ℕ} (hN : 1 ≤ N) : π * √(2 * N / 3) = 2 * sad N * N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 0 < √(6 * (N : ℝ)) := sqrt_pos.2 (by positivity)
  have e1 : √(2 * (N : ℝ) / 3) = √(6 * N) / 3 := by
    rw [show 2 * (N : ℝ) / 3 = 6 * N / 3 ^ 2 by ring, sqrt_div (by positivity),
      sqrt_sq (by norm_num)]
  have h2 : √(6 * (N : ℝ)) ^ 2 = 6 * N := sq_sqrt (by positivity)
  rw [e1, sad]
  field_simp
  linear_combination h2

theorem sqrt_lower {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : (1 - y) * (1 + y / 2) ≤ √(1 - y) := by
  refine le_sqrt_of_sq_le ?_
  have a : (1 - y) * (1 + y / 2) ^ 2 ≤ 1 := by nlinarith [pow_nonneg h0 3, sq_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 h1)]

theorem E_ratio {N t : ℕ} (ht : t < N) :
    E N * exp (-(sad N * t) - sad N * t ^ 2 / N) ≤ E (N - t) := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht' : (t : ℝ) ≤ N := by exact_mod_cast ht.le
  have hs := sad_pos (show 1 ≤ N by omega)
  have hy0 : (0 : ℝ) ≤ t / N := by positivity
  have hy1 : (t : ℝ) / N ≤ 1 := (div_le_one h0).2 ht'
  rw [E, E, ← exp_add]
  refine exp_le_exp.2 ?_
  have e : (2 : ℝ) * (N - t : ℕ) / 3 = 2 * N / 3 * (1 - t / N) := by
    rw [Nat.cast_sub ht.le]; field_simp
  rw [e, sqrt_mul (by positivity), ← mul_assoc, exponent (show 1 ≤ N by omega)]
  have := mul_le_mul_of_nonneg_left (sqrt_lower hy0 hy1) (show 0 ≤ 2 * sad N * N by positivity)
  refine le_trans (le_of_eq ?_) this
  field_simp
  ring

/-- The comparison function of the induction. -/
noncomputable def f (N : ℕ) : ℝ := E N / (N : ℝ) ^ 30

theorem f_pos {N : ℕ} (hN : 1 ≤ N) : 0 < f N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  have : 0 < E N := exp_pos _
  unfold f; positivity

theorem f_ratio {N t : ℕ} (ht : t < N) :
    f N * (exp (-(sad N * t)) * (1 + (30 - sad N * t) * t / N)) ≤ f (N - t) := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht' : (t : ℝ) < N := by exact_mod_cast ht
  have hc : ((N - t : ℕ) : ℝ) = N - t := Nat.cast_sub ht.le
  have hd : (0 : ℝ) < N - t := by linarith
  have h1 : ((N : ℝ) - t) ^ 30 ≤ N ^ 30 * exp (-(30 * (t / N))) := by
    have a : (N : ℝ) - t ≤ N * exp (-(t / N)) := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (-((t : ℝ) / N))) h0.le
      refine le_trans (le_of_eq ?_) this
      field_simp
      ring
    refine (pow_le_pow_left₀ hd.le a 30).trans (le_of_eq ?_)
    rw [mul_pow, ← exp_nat_mul]
    congr 2; push_cast; ring
  have h2 := E_ratio ht
  have hE : 0 < E N := exp_pos _
  unfold f
  rw [hc, le_div_iff₀ (by positivity)]
  have h3 : 1 + (30 - sad N * t) * t / N ≤ exp ((30 - sad N * t) * t / N) := by
    have := add_one_le_exp ((30 - sad N * t) * t / N); linarith
  calc _ ≤ E N / (N : ℝ) ^ 30 * (exp (-(sad N * t)) * exp ((30 - sad N * t) * t / N)) *
        (N ^ 30 * exp (-(30 * (t / N)))) := by
        have p1 : 0 ≤ E N / (N : ℝ) ^ 30 * (exp (-(sad N * t)) * exp ((30 - sad N * t) * t / N)) := by
          positivity
        refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans
          (mul_le_mul_of_nonneg_left h1 p1)
        gcongr
    _ = E N * (exp (-(sad N * t)) * exp ((30 - sad N * t) * t / N) * exp (-(30 * (t / N)))) := by
        field_simp
    _ = E N * exp (-(sad N * t) - sad N * t ^ 2 / N) := by
        rw [← exp_add, ← exp_add]; congr 2; ring
    _ ≤ _ := h2

/-! ### One value of `k` -/

theorem hasSum_choose (j : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    HasSum (fun n : ℕ => ((n + j).choose j : ℝ) * y ^ n) (1 / (1 - y) ^ (j + 1)) :=
  hasSum_choose_mul_geometric_of_norm_lt_one j (by rwa [norm_eq_abs, abs_of_nonneg h0])

theorem choose_two (n : ℕ) : (((n + 2).choose 2 : ℕ) : ℝ) = (n + 1) * (n + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, Nat.choose_succ_succ' (n + 2) 1, Nat.cast_add, ih,
      Nat.choose_one_right]
    push_cast; ring

theorem choose_three (n : ℕ) :
    (((n + 3).choose 3 : ℕ) : ℝ) = (n + 1) * (n + 2) * (n + 3) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by ring, Nat.choose_succ_succ' (n + 3) 2, Nat.cast_add, ih,
      show n + 3 = (n + 1) + 2 by ring, choose_two]
    push_cast; ring

/-- The term with `t = k (v + 1)`. -/
noncomputable def term (N k v : ℕ) : ℝ :=
  ((v : ℝ) + 1) * (exp (-(sad N * (k * (v + 1) : ℕ))) *
    (1 + (30 - sad N * (k * (v + 1) : ℕ)) * (k * (v + 1) : ℕ) / N))

theorem column {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hz : sad N * k ≤ 1) (hs : 31 ≤ sad N * N) :
    exp (-(sad N * k)) / (1 - exp (-(sad N * k))) ^ 2
      + 18 * k * exp (-(sad N * k)) / (N * (1 - exp (-(sad N * k))) ^ 3)
      ≤ ∑ v ∈ (range N).filter (fun v => k * (v + 1) < N), term N k v := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hα := sad_pos hN
  set α := sad N with hαdef
  have hz0 : 0 < α * k := by positivity
  set y := exp (-(α * k)) with hy
  have y0 : 0 < y := exp_pos _
  have y1 : y < 1 := exp_neg_lt_one hz0
  have hlow : α * k / 2 ≤ 1 - y := by
    have := one_sub_exp_lower hz0.le
    nlinarith
  have hD : 0 < 1 - y := by linarith
  let a : ℕ → ℝ := fun v => y * (((v + 1).choose 1 : ℝ) * y ^ v
    + 30 * k / N * (((v + 2).choose 2 : ℝ) * y ^ v)
    - 6 * α * k ^ 2 / N * (((v + 3).choose 3 : ℝ) * y ^ v))
  have hsum : HasSum a (y * (1 / (1 - y) ^ 2 + 30 * k / N * (1 / (1 - y) ^ 3)
      - 6 * α * k ^ 2 / N * (1 / (1 - y) ^ 4))) :=
    (((hasSum_choose 1 y0.le y1).add ((hasSum_choose 2 y0.le y1).mul_left _)).sub
      ((hasSum_choose 3 y0.le y1).mul_left _)).mul_left _
  have hterm : ∀ v : ℕ, term N k v = y * (y ^ v * ((v + 1) + 30 * k / N * (v + 1) ^ 2
      - α * k ^ 2 / N * (v + 1) ^ 3)) := by
    intro v
    have : exp (-(α * (k * (v + 1) : ℕ))) = y * y ^ v := by
      rw [← pow_succ', hy, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [term, ← hαdef, this]
    push_cast; field_simp; ring
  have hle : ∀ v, a v ≤ term N k v := by
    intro v
    rw [hterm]
    simp only [a]
    rw [Nat.choose_one_right, choose_two, choose_three]
    refine mul_le_mul_of_nonneg_left ?_ y0.le
    have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    have e1 : ((v : ℝ) + 1) * (v + 2) / 2 ≤ (v + 1) ^ 2 := by nlinarith
    have e2 : ((v : ℝ) + 1) ^ 3 ≤ 6 * ((v + 1) * (v + 2) * (v + 3) / 6) := by nlinarith [sq_nonneg (v : ℝ)]
    have c1 : 0 ≤ 30 * (k : ℝ) / N := by positivity
    have c2 : 0 ≤ α * (k : ℝ) ^ 2 / N := by positivity
    have d1 := mul_le_mul_of_nonneg_left e1 c1
    have d2 := mul_le_mul_of_nonneg_left e2 c2
    have hyv : 0 ≤ y ^ v := pow_nonneg y0.le v
    have d3 : ((v : ℝ) + 1) + 30 * k / N * ((v + 1) * (v + 2) / 2)
        - α * k ^ 2 / N * (6 * ((v + 1) * (v + 2) * (v + 3) / 6)) ≤
        (v + 1) + 30 * k / N * (v + 1) ^ 2 - α * k ^ 2 / N * (v + 1) ^ 3 := by linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left d3 hyv)
    push_cast; ring
  have htail : ∀ v ∉ (range N).filter (fun v => k * (v + 1) < N), a v ≤ 0 := by
    intro v hv
    refine (hle v).trans ?_
    have h1 : N ≤ k * (v + 1) := by
      by_contra hc
      refine hv (mem_filter.2 ⟨mem_range.2 ?_, by omega⟩)
      nlinarith
    have h2 : (N : ℝ) ≤ (k * (v + 1) : ℕ) := by exact_mod_cast h1
    unfold term
    set t : ℝ := ((k * (v + 1) : ℕ) : ℝ) with ht
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_)
    have h3 : 31 ≤ α * t := hs.trans (mul_le_mul_of_nonneg_left h2 hα.le)
    have h4 : (30 - α * t) * t / N ≤ -1 := by
      rw [div_le_iff₀ hN0]
      nlinarith
    linarith
  have h1 : y * (1 / (1 - y) ^ 2 + 30 * k / N * (1 / (1 - y) ^ 3)
      - 6 * α * k ^ 2 / N * (1 / (1 - y) ^ 4)) ≤
      ∑ v ∈ (range N).filter (fun v => k * (v + 1) < N), a v := by
    have := sum_le_hasSum ((range N).filter (fun v => k * (v + 1) < N))
      (fun v hv => neg_nonneg.2 (htail v hv)) hsum.neg
    rw [sum_neg_distrib] at this
    linarith
  refine le_trans ?_ (h1.trans (sum_le_sum fun v _ => hle v))
  have h5 : 6 * α * k ^ 2 / N * (1 / (1 - y) ^ 4) ≤ 12 * k / N * (1 / (1 - y) ^ 3) := by
    have e : 6 * α * k ^ 2 / N * (1 / (1 - y) ^ 4) = 6 * k / N * (1 / (1 - y) ^ 3) * (α * k / (1 - y)) := by
      field_simp
    have h6 : α * k / (1 - y) ≤ 2 := by rw [div_le_iff₀ hD]; linarith
    rw [e]
    calc _ ≤ 6 * k / N * (1 / (1 - y) ^ 3) * 2 := by gcongr
      _ = _ := by ring
  have h7 := mul_le_mul_of_nonneg_left h5 y0.le
  have e2 : y / (1 - y) ^ 2 + 18 * k * y / (N * (1 - y) ^ 3) =
      y * (1 / (1 - y) ^ 2 + 30 * k / N * (1 / (1 - y) ^ 3)) - y * (12 * k / N * (1 / (1 - y) ^ 3)) := by
    field_simp; ring
  rw [e2]
  linarith

theorem sinh_lower {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) :
    1 / z ^ 2 - 1 / 2 ≤ exp (-z) / (1 - exp (-z)) ^ 2 := by
  have hc := cosh_le_exp_half_sq z
  rw [cosh_eq] at hc
  have hw : exp (z ^ 2 / 2) * (1 - z ^ 2 / 2) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(z ^ 2 / 2))) (exp_pos (z ^ 2 / 2)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h
    linarith
  have hy : exp z * exp (-z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have y0 := exp_pos (-z)
  have y1 : exp (-z) < 1 := exp_neg_lt_one h0
  set y := exp (-z)
  set x := exp z
  set e := exp (z ^ 2 / 2)
  have hz2 : z ^ 2 ≤ 1 := by nlinarith
  have k1 : (x + y - 2) * (1 - z ^ 2 / 2) ≤ z ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show x + y ≤ 2 * e by linarith) (show 0 ≤ 1 - z ^ 2 / 2 by linarith)
    linarith
  have k2 : (1 - y) ^ 2 = y * (x + y - 2) := by linear_combination -hy
  have k3 : 0 < (1 - y) ^ 2 := pow_pos (by linarith) 2
  rw [show 1 / z ^ 2 - 1 / 2 = (1 - z ^ 2 / 2) / z ^ 2 by field_simp, div_le_div_iff₀ (by positivity) k3, k2]
  nlinarith [mul_le_mul_of_nonneg_left k1 y0.le]

theorem basel_tail (Q : ℕ) (hQ : 1 ≤ Q) :
    π ^ 2 / 6 - 1 / Q ≤ ∑ k ∈ range Q, 1 / ((k : ℝ) + 1) ^ 2 := by
  have hmono : ∀ j, ∑ k ∈ range (Q + j), 1 / ((k : ℝ) + 1) ^ 2 + 1 / ((Q + j : ℕ) : ℝ)
      ≤ ∑ k ∈ range Q, 1 / ((k : ℝ) + 1) ^ 2 + (1 : ℝ) / (Q : ℝ) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      refine le_trans ?_ ih
      rw [← Nat.add_assoc, sum_range_succ, add_assoc]
      refine add_le_add_right ?_ _
      have h0 : (0 : ℝ) < ((Q + j : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q + j by omega)
      set m : ℝ := ((Q + j : ℕ) : ℝ)
      rw [Nat.cast_add, Nat.cast_one, div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) h0]
      nlinarith [sq_nonneg m]
  have hz := hasSum_zeta_two
  have hb : ∀ n, ∑ k ∈ range n, 1 / (k : ℝ) ^ 2 ≤ ∑ k ∈ range Q, 1 / ((k : ℝ) + 1) ^ 2 + (1 : ℝ) / (Q : ℝ) := by
    intro n
    have h1 : ∑ k ∈ range n, 1 / (k : ℝ) ^ 2 ≤ ∑ k ∈ range (Q + n + 1), 1 / (k : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => by positivity
    rw [sum_range_succ'] at h1
    have h2 := hmono n
    have h3 : (0 : ℝ) ≤ 1 / ((Q + n : ℕ) : ℝ) := by positivity
    have h4 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
    rw [h4, add_zero] at h1
    simp only [Nat.cast_add, Nat.cast_one] at h1 h2 h3
    linarith
  have := hz.tsum_eq ▸ Real.tsum_le_of_sum_range_le (fun k => by positivity) hb
  linarith

/-- The sum over `k` is at least `N`. -/
theorem total {N : ℕ} (hN : 10000 ≤ N) : ∃ Q : ℕ, (N : ℝ) ≤
    ∑ k ∈ range Q, ∑ v ∈ (range N).filter (fun v => (k + 1) * (v + 1) < N), term N (k + 1) v := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN4 : (10000 : ℝ) ≤ N := by exact_mod_cast hN
  have hα := sad_pos hN1
  have hsq := sad_sq hN1
  set α := sad N with hαdef
  have hp1 := pi_gt_three
  have hp2 := pi_lt_d2
  have q1 : 3 / 2 ≤ α ^ 2 * N := by rw [hsq]; nlinarith
  have q2 : α ^ 2 * N ≤ 5 / 3 := by rw [hsq]; nlinarith
  have hsmall : α ≤ 1 / 50 := by
    by_contra hc
    have : (1 / 50 : ℝ) ^ 2 < α ^ 2 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    nlinarith
  have hbig : 31 ≤ α * N := by nlinarith
  set Q := ⌊1 / α⌋₊ with hQdef
  have hQ1 : (Q : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
  have hQ2 : 1 / (2 * α) ≤ Q := by
    have h := Nat.lt_floor_add_one (1 / α)
    have h2 : 1 ≤ 1 / (2 * α) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : 1 / α = 2 * (1 / (2 * α)) := by field_simp
    rw [← hQdef] at h
    linarith
  have hQpos : 1 ≤ Q := by
    have h2 : (1 : ℝ) ≤ 1 / (2 * α) := by rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast h2.trans hQ2
  have hQα : Q * α ≤ 1 := (le_div_iff₀ hα).1 hQ1
  refine ⟨Q, ?_⟩
  have hk : ∀ k ∈ range Q, 1 / α ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) - 1 / 2
      + (if k = 0 then 5 / 2 / α + 0 else 0) ≤
      ∑ v ∈ (range N).filter (fun v => (k + 1) * (v + 1) < N), term N (k + 1) v := by
    intro k hk
    have hkQ : ((k + 1 : ℕ) : ℝ) ≤ Q := by exact_mod_cast mem_range.1 hk
    have hz : α * (k + 1 : ℕ) ≤ 1 := by nlinarith
    have hz0 : 0 < α * (k + 1 : ℕ) := by positivity
    refine le_trans ?_ (column hN1 (show 1 ≤ k + 1 by omega) hz hbig)
    have h1 := sinh_lower hz0 hz
    rw [← hαdef]
    have e : 1 / α ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) = 1 / (α * (k + 1 : ℕ)) ^ 2 := by
      push_cast; field_simp
    rw [e]
    refine add_le_add h1 ?_
    have y1 := exp_neg_lt_one hz0
    split_ifs with h0
    · subst h0
      simp only [zero_add, Nat.cast_one, mul_one, add_zero] at *
      have y2 : 1 - exp (-α) ≤ α := by have := add_one_le_exp (-α); linarith
      have y3 : 49 / 50 ≤ exp (-α) := by have := add_one_le_exp (-α); linarith
      have y4 : 0 < 1 - exp (-α) := by linarith
      calc 5 / 2 / α ≤ 18 * (49 / 50) / (N * α ^ 3) := by
            rw [div_le_div_iff₀ hα (by positivity)]
            have : (N : ℝ) * α ^ 3 = α ^ 2 * N * α := by ring
            rw [this]; nlinarith
        _ ≤ _ := by gcongr
    · have : 0 < 1 - exp (-(α * (k + 1 : ℕ))) := by linarith
      positivity
  refine le_trans ?_ (sum_le_sum hk)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq' (range Q) 0, if_pos (mem_range.2 hQpos),
    sum_const, card_range, nsmul_eq_mul]
  have hb := mul_le_mul_of_nonneg_left (basel_tail Q hQpos) (show 0 ≤ 1 / α ^ 2 by positivity)
  have e1 : 1 / α ^ 2 * (π ^ 2 / 6 - 1 / Q) = N - 1 / α ^ 2 * (1 / Q) := by
    rw [mul_sub, ← hsq]; field_simp
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have e2 : 1 / α ^ 2 * (1 / (Q : ℝ)) ≤ 2 / α := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hα]
    have := (div_le_iff₀ (by positivity)).1 hQ2
    nlinarith
  have e3 : 5 / 2 / α = 2 / α + 1 / α * (1 / 2) := by field_simp; norm_num
  rw [e1] at hb
  rw [e3]
  have := mul_le_mul_of_nonneg_right hQ1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  linarith

/-- The induction. -/
theorem growth (a : ℕ → ℝ) (h1 : ∀ N, 1 ≤ a N)
    (hrec : ∀ N Q : ℕ, ∑ k ∈ range Q, ∑ v ∈ (range N).filter (fun v => (k + 1) * (v + 1) < N),
      ((v : ℝ) + 1) * a (N - (k + 1) * (v + 1)) ≤ N * a N) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → c * f N ≤ a N := by
  refine ⟨1 / E 10000, by have : 0 < E 10000 := exp_pos _
                          positivity, fun N => ?_⟩
  have hE0 : 0 < E 10000 := exp_pos _
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rcases le_total N 10000 with h | h
    · refine le_trans ?_ (h1 N)
      rw [one_div_mul_eq_div, div_le_one hE0]
      have hmon : E N ≤ E 10000 := by
        unfold E
        have : (N : ℝ) ≤ (10000 : ℕ) := by exact_mod_cast h
        gcongr
      refine le_trans ?_ hmon
      exact div_le_self (exp_pos _).le (one_le_pow₀ (by exact_mod_cast hN))
    · obtain ⟨Q, hQ⟩ := total h
      have hf := f_pos hN
      have hc : 0 < 1 / E 10000 * f N := by positivity
      have h2 := (mul_le_mul_of_nonneg_left hQ hc.le)
      have h3 : 1 / E 10000 * f N * ∑ k ∈ range Q,
          ∑ v ∈ (range N).filter (fun v => (k + 1) * (v + 1) < N), term N (k + 1) v ≤ N * a N := by
        refine le_trans ?_ (hrec N Q)
        rw [mul_sum]
        refine sum_le_sum fun k _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun v hv => ?_
        have hlt := (mem_filter.1 hv).2
        have hpos : 0 < (k + 1) * (v + 1) := by positivity
        have h4 := ih (N - (k + 1) * (v + 1)) (by omega) (by omega)
        have h5 := mul_le_mul_of_nonneg_left (f_ratio hlt) (show 0 ≤ 1 / E 10000 by positivity)
        have h6 := mul_le_mul_of_nonneg_left (h5.trans h4) (show (0 : ℝ) ≤ (v : ℝ) + 1 by positivity)
        refine le_trans (le_of_eq ?_) h6
        unfold term; ring
      have h7 := h2.trans h3
      rw [mul_comm] at h7
      exact le_of_mul_le_mul_left h7 hN0

end Forcibly
