import GraphicalPartitionsFormula.Column

/-!
# A lower bound for a sequence with the recurrence of the partitions without parts equal to 1

If `N a(N) ≥ ∑ m a(N - k m)` over `m ≥ 2`, then `a(N) ≥ c exp (π √(2N/3)) / N ^ (7/4)`. The method is that of Erdős:
induction on `N`. The true power is `3/2`, and the difference absorbs the errors.
-/

open Finset Real

namespace GraphicalPartitionsFormula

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

theorem sqrt_lower {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 1 - y / 2 - y ^ 2 / 8 - y ^ 3 / 2 ≤ √(1 - y) := by
  rcases le_total y (19 / 20) with h | h
  · refine le_sqrt_of_sq_le ?_
    have a : 0 ≤ y ^ 3 * (7 / 8 - 33 / 64 * y - y ^ 2 / 8 - y ^ 3 / 4) := by
      refine mul_nonneg (by positivity) ?_
      have h2 : y ^ 2 ≤ (19 / 20) ^ 2 := pow_le_pow_left₀ h0 h 2
      have h3 : y ^ 3 ≤ (19 / 20) ^ 3 := pow_le_pow_left₀ h0 h 3
      norm_num at h2 h3
      linarith
    linarith [show (1 - y / 2 - y ^ 2 / 8 - y ^ 3 / 2) ^ 2 =
      1 - y - y ^ 3 * (7 / 8 - 33 / 64 * y - y ^ 2 / 8 - y ^ 3 / 4) by ring]
  · refine le_trans ?_ (sqrt_nonneg _)
    have h2 : (19 / 20 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    have h3 : (19 / 20 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    norm_num at h2 h3
    linarith

theorem E_ratio {N t : ℕ} (ht : t < N) :
    E N * exp (-(sad N * t) - sad N * t ^ 2 / (4 * N) - sad N * t ^ 3 / N ^ 2) ≤ E (N - t) := by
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
noncomputable def f (N : ℕ) : ℝ := E N / (N : ℝ) ^ (7 / 4 : ℝ)

theorem f_pos {N : ℕ} (hN : 1 ≤ N) : 0 < f N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  have : 0 < E N := exp_pos _
  unfold f; positivity

/-- What the comparison function loses, relative to `exp (-α t)`. -/
noncomputable def corr (N t : ℕ) : ℝ :=
  7 / 4 * t / N - sad N * t ^ 2 / (4 * N) - sad N * t ^ 3 / N ^ 2

theorem f_ratio {N t : ℕ} (ht : t < N) :
    f N * (exp (-(sad N * t)) * (1 + corr N t)) ≤ f (N - t) := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht' : (t : ℝ) < N := by exact_mod_cast ht
  have hc : ((N - t : ℕ) : ℝ) = N - t := Nat.cast_sub ht.le
  have hd : (0 : ℝ) < N - t := by linarith
  have h1 : ((N : ℝ) - t) ^ (7 / 4 : ℝ) ≤ (N : ℝ) ^ (7 / 4 : ℝ) * exp (-(7 / 4 * t / N)) := by
    have a : (N : ℝ) - t ≤ N * exp (-(t / N)) := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (-((t : ℝ) / N))) h0.le
      refine le_trans (le_of_eq ?_) this
      field_simp
      ring
    refine (rpow_le_rpow hd.le a (by norm_num)).trans (le_of_eq ?_)
    rw [mul_rpow h0.le (exp_pos _).le, ← exp_mul]
    congr 2; ring
  have h2 := E_ratio ht
  have hE : 0 < E N := exp_pos _
  have hP : 0 < (N : ℝ) ^ (7 / 4 : ℝ) := by positivity
  unfold f
  rw [hc, le_div_iff₀ (by positivity)]
  have h3 : 1 + corr N t ≤ exp (corr N t) := by linarith [add_one_le_exp (corr N t)]
  calc _ ≤ E N / (N : ℝ) ^ (7 / 4 : ℝ) * (exp (-(sad N * t)) * exp (corr N t)) *
        ((N : ℝ) ^ (7 / 4 : ℝ) * exp (-(7 / 4 * t / N))) := by
        have p1 : 0 ≤ E N / (N : ℝ) ^ (7 / 4 : ℝ) * (exp (-(sad N * t)) * exp (corr N t)) := by positivity
        refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans (mul_le_mul_of_nonneg_left h1 p1)
        gcongr
    _ = E N * (exp (-(sad N * t)) * exp (corr N t) * exp (-(7 / 4 * t / N))) := by
        field_simp
    _ = E N * exp (-(sad N * t) - sad N * t ^ 2 / (4 * N) - sad N * t ^ 3 / N ^ 2) := by
        rw [← exp_add, ← exp_add]; congr 2; unfold corr; ring
    _ ≤ _ := h2

/-- The term with `t = k (v + 2)`. -/
noncomputable def term (N k v : ℕ) : ℝ :=
  ((v : ℝ) + 2) * (exp (-(sad N * (k * (v + 2) : ℕ))) * (1 + corr N (k * (v + 2))))

/-- The values of `v` for which the term is in the recurrence. -/
def rng (N k : ℕ) : Finset ℕ := (range N).filter fun v => k * (v + 2) + 1 < N

theorem corr_neg {N t : ℕ} (hN : 2 ≤ N) (hs : 40 ≤ sad N * N) (h : N ≤ t + 1) : 1 + corr N t ≤ 0 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) ≤ t + 1 := by exact_mod_cast h
  have hα := sad_pos (show 1 ≤ N by omega)
  unfold corr
  set α := sad N
  have h2 : (N : ℝ) / 2 ≤ t := by linarith
  have h3 : 0 ≤ α * (t : ℝ) ^ 3 / N ^ 2 := by positivity
  have h4 : 20 ≤ α * t := by nlinarith
  have h5 : 1 / 2 ≤ (t : ℝ) / N := by rw [le_div_iff₀ hN0]; linarith
  have e : 7 / 4 * (t : ℝ) / N - α * t ^ 2 / (4 * N) = (t / N) * (7 / 4 - α * t / 4) := by field_simp
  rw [e]
  nlinarith

theorem column {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k) (hx : sad N * k ≤ 3) (hs : 40 ≤ sad N * N) :
    (1 / (sad N * k) ^ 2 - 1 / 12) + 7 / 4 * k / N * (2 / (sad N * k) ^ 3 - 3 / (sad N * k) ^ 2)
      - sad N * k ^ 2 / (4 * N) * (6 / (sad N * k) ^ 4 + 1 / (sad N * k) ^ 2)
      - sad N * k ^ 3 / N ^ 2 * (24 * (6561 / (sad N * k) ^ 5))
      - exp (-(sad N * k)) - 7 / 4 * k / N ≤ ∑ v ∈ rng N k, term N k v := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hα := sad_pos (show 1 ≤ N by omega)
  have hz0 : 0 < sad N * k := by positivity
  have b1 := A1_lower hz0 hx
  have b2 := mul_le_mul_of_nonneg_left (A2_lower hz0) (show 0 ≤ 7 / 4 * (k : ℝ) / N by positivity)
  have b3 := mul_le_mul_of_nonneg_left (A3_upper hz0) (show 0 ≤ sad N * (k : ℝ) ^ 2 / (4 * N) by positivity)
  have b4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A4_upper hz0 hx) (show (0 : ℝ) ≤ 24 by norm_num))
    (show 0 ≤ sad N * (k : ℝ) ^ 3 / N ^ 2 by positivity)
  have hcorr : ∀ v : ℕ, v ∉ rng N k → term N k v ≤ 0 := by
    intro v hv
    have h1 : N ≤ k * (v + 2) + 1 := by
      by_contra hc
      refine hv (mem_filter.2 ⟨mem_range.2 ?_, by omega⟩)
      nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (corr_neg hN hs h1))
  unfold term corr at *
  set α := sad N with hαdef
  set y := exp (-(α * k)) with hy
  have y0 : 0 < y := exp_pos _
  have y1 : y < 1 := exp_neg_lt_one hz0
  have hD : 0 < 1 - y := by linarith
  -- the sum over all the heights `n + 1`, with the fourth power replaced by a larger polynomial
  let a : ℕ → ℝ := fun n => y * (((n + 1).choose 1 : ℝ) * y ^ n
    + 7 / 4 * k / N * (2 * (((n + 2).choose 2 : ℝ) * y ^ n) - ((n + 1).choose 1 : ℝ) * y ^ n)
    - α * k ^ 2 / (4 * N) * (6 * (((n + 3).choose 3 : ℝ) * y ^ n) - 6 * (((n + 2).choose 2 : ℝ) * y ^ n)
      + ((n + 1).choose 1 : ℝ) * y ^ n)
    - α * k ^ 3 / N ^ 2 * (24 * (((n + 4).choose 4 : ℝ) * y ^ n)))
  have s1 := hasSum_choose 1 y0.le y1
  have s2 := hasSum_choose 2 y0.le y1
  have s3 := hasSum_choose 3 y0.le y1
  have s4 := hasSum_choose 4 y0.le y1
  have hsum : HasSum a (y * (1 / (1 - y) ^ 2 + 7 / 4 * k / N * (2 * (1 / (1 - y) ^ 3) - 1 / (1 - y) ^ 2)
      - α * k ^ 2 / (4 * N) * (6 * (1 / (1 - y) ^ 4) - 6 * (1 / (1 - y) ^ 3) + 1 / (1 - y) ^ 2)
      - α * k ^ 3 / N ^ 2 * (24 * (1 / (1 - y) ^ 5)))) :=
    (((s1.add (((s2.mul_left 2).sub s1).mul_left _)).sub
      ((((s3.mul_left 6).sub (s2.mul_left 6)).add s1).mul_left _)).sub ((s4.mul_left 24).mul_left _)).mul_left _
  have hpoly : ∀ n : ℕ, a n ≤ y * y ^ n * ((n + 1) + 7 / 4 * k / N * (n + 1) ^ 2
      - α * k ^ 2 / (4 * N) * (n + 1) ^ 3 - α * k ^ 3 / N ^ 2 * (n + 1) ^ 4) := by
    intro n
    simp only [a]
    rw [Nat.choose_one_right, choose_two, choose_three, choose_four]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : ((n : ℝ) + 1) ^ 4 ≤ (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
      have : ((n : ℝ) + 1) ^ 4 = (n + 1) * (n + 1) * (n + 1) * (n + 1) := by ring
      rw [this]; gcongr <;> norm_num
    have d1 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ α * (k : ℝ) ^ 3 / N ^ 2 by positivity)
    have hyn : 0 ≤ y * y ^ n := by positivity
    have d2 := mul_le_mul_of_nonneg_left (neg_le_neg d1) hyn
    push_cast
    have : ∀ A B C : ℝ, y * (((n : ℝ) + 1) * y ^ n + A * (2 * ((n + 1) * (n + 2) / 2 * y ^ n) - (n + 1) * y ^ n)
        - B * (6 * ((n + 1) * (n + 2) * (n + 3) / 6 * y ^ n) - 6 * ((n + 1) * (n + 2) / 2 * y ^ n) + (n + 1) * y ^ n)
        - C * (24 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) / 24 * y ^ n)))
        = y * y ^ n * ((n + 1) + A * (n + 1) ^ 2 - B * (n + 1) ^ 3) + y * y ^ n * -(C * ((n + 1) * (n + 2) * (n + 3) * (n + 4))) := by
      intro A B C; ring
    rw [this]
    refine (add_le_add_right d2 _).trans (le_of_eq ?_)
    ring
  have hterm : ∀ v : ℕ, ((v : ℝ) + 2) * (exp (-(α * (k * (v + 2) : ℕ))) *
      (1 + (7 / 4 * (k * (v + 2) : ℕ) / N - α * (k * (v + 2) : ℕ) ^ 2 / (4 * N) - α * (k * (v + 2) : ℕ) ^ 3 / N ^ 2)))
      = y * y ^ (v + 1) * (((v + 1 : ℕ) + 1) + 7 / 4 * k / N * ((v + 1 : ℕ) + 1) ^ 2
      - α * k ^ 2 / (4 * N) * ((v + 1 : ℕ) + 1) ^ 3 - α * k ^ 3 / N ^ 2 * ((v + 1 : ℕ) + 1) ^ 4) := by
    intro v
    have : exp (-(α * (k * (v + 2) : ℕ))) = y * y ^ (v + 1) := by
      rw [← pow_succ', hy, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [this]
    push_cast; field_simp; ring
  have hshift := (hasSum_nat_add_iff' 1).2 hsum
  rw [sum_range_one] at hshift
  have hle : ∀ v, a (v + 1) ≤ _ := fun v => (hpoly (v + 1)).trans (hterm v).symm.le
  have h1 := sum_le_hasSum (rng N k) (fun v hv => neg_nonneg.2 ((hle v).trans (hcorr v hv))) hshift.neg
  rw [sum_neg_distrib] at h1
  have h2 := sum_le_sum fun v (_ : v ∈ rng N k) => hle v
  have h0 : a 0 ≤ y + 7 / 4 * k / N := by
    refine (hpoly 0).trans ?_
    have q1 : 0 ≤ α * (k : ℝ) ^ 2 / (4 * N) := by positivity
    have q2 : 0 ≤ α * (k : ℝ) ^ 3 / N ^ 2 := by positivity
    have q3 : 0 ≤ 7 / 4 * (k : ℝ) / N := by positivity
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one, pow_zero]
    nlinarith
  refine le_trans ?_ ((neg_le_neg_iff.1 h1).trans h2)
  refine le_trans ?_ (sub_le_sub_left h0 _)
  have e : y * (1 / (1 - y) ^ 2 + 7 / 4 * k / N * (2 * (1 / (1 - y) ^ 3) - 1 / (1 - y) ^ 2)
      - α * k ^ 2 / (4 * N) * (6 * (1 / (1 - y) ^ 4) - 6 * (1 / (1 - y) ^ 3) + 1 / (1 - y) ^ 2)
      - α * k ^ 3 / N ^ 2 * (24 * (1 / (1 - y) ^ 5)))
      = y / (1 - y) ^ 2 + 7 / 4 * k / N * (2 * (y / (1 - y) ^ 3) - y / (1 - y) ^ 2)
      - α * k ^ 2 / (4 * N) * (6 * (y / (1 - y) ^ 4) - 6 * (y / (1 - y) ^ 3) + y / (1 - y) ^ 2)
      - α * k ^ 3 / N ^ 2 * (24 * (y / (1 - y) ^ 5)) := by ring
  rw [e]
  linarith

end GraphicalPartitionsFormula
