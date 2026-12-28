import ZeilbergerUnfairBet.Exact.Second
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The main term as an exponential, to second order
-/

namespace LittExact

theorem log_second {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖Complex.log (1 + z) - z + z ^ 2 / 2‖ ≤ ‖z‖ ^ 3 := by
  have h := Complex.norm_log_sub_logTaylor_le 2 (z := z) (by linarith)
  have e : Complex.logTaylor 3 z = z - z ^ 2 / 2 := by
    simp [Complex.logTaylor, Finset.sum_range_succ]; ring
  rw [show (2 + 1 : ℕ) = 3 by norm_num, e] at h
  have h1 : (1 - ‖z‖)⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) (show (1:ℝ) / 2 ≤ 1 - ‖z‖ by linarith)).trans (by norm_num)
  have h0 := norm_nonneg z
  calc _ = ‖Complex.log (1 + z) - (z - z ^ 2 / 2)‖ := by congr 1; ring
    _ ≤ _ := h
    _ ≤ ‖z‖ ^ 3 * 2 / 3 := by push_cast; norm_num; gcongr
    _ ≤ _ := by nlinarith [pow_nonneg h0 3]

/-- `(1 - r)⁻¹ (1 + K / (1 - r)) ^ (-(N + 1))` against `exp (- N K)`. -/
theorem pow_exp {Y u : ℝ} (hY : 1 ≤ Y) {K r : ℂ} {N : ℕ} (hu : ‖K‖ ≤ u) (hu' : ‖r‖ ≤ u) (hNK : N * ‖K‖ ≤ Y)
    (hre : 0 ≤ K.re) (hYu : 100 * Y * u ≤ 1) :
    ‖(1 - r)⁻¹ * ((1 + K / (1 - r))⁻¹) ^ (N + 1) - Complex.exp (-(N * K)) * (1 + (r - N * K * r - K + N * K ^ 2 / 2))‖ ≤
      1000 * Y ^ 2 * u ^ 2 := by
  have hu0 : 0 ≤ u := (norm_nonneg _).trans hu
  have hu1 : u ≤ 1 / 100 := by nlinarith
  have hY0 : 0 < Y := by linarith
  have hl1 : 99 / 100 ≤ ‖1 - r‖ := by
    have := norm_sub_norm_le (1:ℂ) r
    rw [norm_one] at this; linarith
  have hl0 : 1 - r ≠ 0 := fun h => by rw [h, norm_zero] at hl1; linarith
  have hli : ‖(1 - r)⁻¹‖ ≤ 100 / 99 := by
    rw [norm_inv]; exact (inv_anti₀ (by norm_num) hl1).trans (by norm_num)
  have hinv : ‖(1 - r)⁻¹ - 1 - r‖ ≤ 2 * u ^ 2 := by
    have e : (1 - r)⁻¹ - 1 - r = r ^ 2 * (1 - r)⁻¹ := by field_simp; ring
    rw [e, norm_mul, norm_pow]
    calc ‖r‖ ^ 2 * ‖(1 - r)⁻¹‖ ≤ u ^ 2 * (100 / 99) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg u]
  set z := K / (1 - r) with hz
  have hzK : ‖z‖ ≤ 2 * ‖K‖ := by
    rw [hz, div_eq_mul_inv, norm_mul]
    nlinarith [norm_nonneg K]
  have hzu : ‖z‖ ≤ 2 * u := hzK.trans (by linarith)
  have hz2 : ‖z‖ ≤ 1 / 2 := by linarith
  have hz1 : 1 + z ≠ 0 := fun h => by
    have := norm_sub_norm_le (1:ℂ) (-z)
    rw [sub_neg_eq_add, h, norm_zero, norm_one, norm_neg] at this; linarith
  have hN0 : (0:ℝ) ≤ N := by positivity
  have hNz : N * ‖z‖ ≤ 2 * Y := by nlinarith
  -- the exponent
  set S : ℂ := N * K * r - N * K ^ 2 / 2 + K with hS
  set L : ℂ := (N + 1) * Complex.log (1 + z) - N * K with hL
  have hlog := log_second hz2
  have hLS : ‖L - S‖ ≤ 30 * Y * u ^ 2 := by
    have hzd : z - K = K * r + K * r ^ 2 * (1 - r)⁻¹ := by
      rw [hz]; field_simp; ring
    have hzd2 : ‖z - K‖ ≤ 2 * ‖K‖ * u := by
      rw [hz, show K / (1 - r) - K = K * r * (1 - r)⁻¹ by field_simp; ring, norm_mul, norm_mul]
      calc ‖K‖ * ‖r‖ * ‖(1 - r)⁻¹‖ ≤ ‖K‖ * u * (100 / 99) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg K) hu0]
    have e : L - S = (N + 1) * (Complex.log (1 + z) - z + z ^ 2 / 2) + N * (K * r ^ 2 * (1 - r)⁻¹) -
        N * ((z - K) * (z + K) / 2) + (z - K) - z ^ 2 / 2 := by
      rw [hL, hS]; linear_combination (N : ℂ) * hzd
    have a1 : ‖((N:ℂ) + 1) * (Complex.log (1 + z) - z + z ^ 2 / 2)‖ ≤ 9 * Y * u ^ 2 := by
      have : ‖((N:ℂ) + 1)‖ = N + 1 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [norm_mul, this]
      calc (N + 1) * ‖Complex.log (1 + z) - z + z ^ 2 / 2‖ ≤ (N + 1) * ‖z‖ ^ 3 := by gcongr
        _ = (N * ‖z‖ + ‖z‖) * ‖z‖ ^ 2 := by ring
        _ ≤ (2 * Y + 1 / 4 * Y) * (2 * u) ^ 2 := by
            gcongr
            linarith
        _ = _ := by ring
    have a2 : ‖(N:ℂ) * (K * r ^ 2 * (1 - r)⁻¹)‖ ≤ 2 * Y * u ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      calc N * (‖K‖ * ‖r‖ ^ 2 * ‖(1 - r)⁻¹‖) = (N * ‖K‖) * ‖r‖ ^ 2 * ‖(1 - r)⁻¹‖ := by ring
        _ ≤ Y * u ^ 2 * (100 / 99) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hY0.le (sq_nonneg u)]
    have a3 : ‖(N:ℂ) * ((z - K) * (z + K) / 2)‖ ≤ 3 * Y * u ^ 2 := by
      have h1 : ‖z + K‖ ≤ 3 * u := (norm_add_le _ _).trans (by linarith)
      rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
      calc N * (‖z - K‖ * ‖z + K‖ / 2) ≤ N * ((2 * ‖K‖ * u) * (3 * u) / 2) := by gcongr
        _ = 3 * (N * ‖K‖) * u ^ 2 := by ring
        _ ≤ _ := by gcongr
    have a4 : ‖z - K‖ ≤ 2 * Y * u ^ 2 := hzd2.trans (by
      calc 2 * ‖K‖ * u ≤ 2 * u * u := by gcongr
        _ = 2 * 1 * u ^ 2 := by ring
        _ ≤ _ := by gcongr)
    have a5 : ‖z ^ 2 / 2‖ ≤ 2 * Y * u ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      calc ‖z‖ ^ 2 / 2 ≤ (2 * u) ^ 2 / 2 := by gcongr
        _ = 2 * 1 * u ^ 2 := by ring
        _ ≤ _ := by gcongr
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have b1 := norm_add_le ((N + 1) * (Complex.log (1 + z) - z + z ^ 2 / 2) + N * (K * r ^ 2 * (1 - r)⁻¹) -
        N * ((z - K) * (z + K) / 2)) (z - K)
    have b2 := norm_sub_le ((N + 1) * (Complex.log (1 + z) - z + z ^ 2 / 2) + N * (K * r ^ 2 * (1 - r)⁻¹))
        (N * ((z - K) * (z + K) / 2))
    have b3 := norm_add_le ((N + 1) * (Complex.log (1 + z) - z + z ^ 2 / 2)) (N * (K * r ^ 2 * (1 - r)⁻¹))
    have : 0 ≤ Y * u ^ 2 := by positivity
    linarith
  have hSn : ‖S‖ ≤ 3 * Y * u := by
    have b1 := norm_add_le (N * K * r - N * K ^ 2 / 2) K
    have b2 := norm_sub_le ((N:ℂ) * K * r) (N * K ^ 2 / 2)
    have b3 : ‖(N:ℂ) * K * r‖ ≤ Y * u := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]; gcongr
    have b4 : ‖(N:ℂ) * K ^ 2 / 2‖ ≤ Y * u / 2 := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
      calc N * ‖K‖ ^ 2 / 2 = (N * ‖K‖) * ‖K‖ / 2 := by ring
        _ ≤ _ := by gcongr
    have : u ≤ Y * u := by nlinarith
    have : 0 ≤ Y * u := by positivity
    rw [hS]; linarith
  have hYu2 : Y * u ^ 2 ≤ Y * u / 100 := by nlinarith [mul_nonneg hY0.le hu0]
  have hLn : ‖L‖ ≤ 4 * Y * u := by
    have := norm_add_le (L - S) S
    rw [sub_add_cancel] at this
    have : 0 ≤ Y * u := by positivity
    linarith
  have hL1 : ‖L‖ ≤ 1 := by linarith
  have hexpL : ‖Complex.exp (-L) - 1 + S‖ ≤ 46 * Y ^ 2 * u ^ 2 := by
    have h1 := Complex.norm_exp_sub_one_sub_id_le (x := -L) (by rwa [norm_neg])
    rw [norm_neg] at h1
    have e : Complex.exp (-L) - 1 + S = (Complex.exp (-L) - 1 - -L) - (L - S) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add h1 hLS).trans ?_)
    have h2 : ‖L‖ ^ 2 ≤ (4 * Y * u) ^ 2 := by gcongr
    have h3 : Y * u ^ 2 ≤ Y ^ 2 * u ^ 2 := by gcongr; nlinarith
    nlinarith
  have hpow : ((1 + z)⁻¹) ^ (N + 1) = Complex.exp (-(N * K)) * Complex.exp (-L) := by
    rw [← Complex.exp_add, show -(N * K) + -L = ((N + 1 : ℕ) : ℂ) * -Complex.log (1 + z) by rw [hL]; push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_log hz1]
  have hexp1 : ‖Complex.exp (-(N * K))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : (-((N:ℂ) * K)).re = -(N * K.re) := by simp [Complex.mul_re]
    rw [this]; linarith [mul_nonneg hN0 hre]
  rw [hpow]
  have e : (1 - r)⁻¹ * (Complex.exp (-(N * K)) * Complex.exp (-L)) -
      Complex.exp (-(N * K)) * (1 + (r - N * K * r - K + N * K ^ 2 / 2)) =
      Complex.exp (-(N * K)) * (((1 - r)⁻¹ - 1 - r) * Complex.exp (-L) + (1 + r) * (Complex.exp (-L) - 1 + S) - r * S) := by
    rw [hS]; ring
  rw [e, norm_mul]
  have hexpL2 : ‖Complex.exp (-L)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    have h1 : (-L).re ≤ 1 := (Complex.re_le_norm _).trans (by rwa [norm_neg])
    exact (Real.exp_le_exp.2 h1).trans (by linarith [Real.exp_one_lt_d9])
  have c1 : ‖((1 - r)⁻¹ - 1 - r) * Complex.exp (-L)‖ ≤ 2 * u ^ 2 * 3 := by rw [norm_mul]; gcongr
  have c2 : ‖(1 + r) * (Complex.exp (-L) - 1 + S)‖ ≤ 2 * (46 * Y ^ 2 * u ^ 2) := by
    have : ‖1 + r‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    rw [norm_mul]; gcongr
  have c3 : ‖r * S‖ ≤ u * (3 * Y * u) := by rw [norm_mul]; gcongr
  have d1 := norm_sub_le (((1 - r)⁻¹ - 1 - r) * Complex.exp (-L) + (1 + r) * (Complex.exp (-L) - 1 + S)) (r * S)
  have d2 := norm_add_le (((1 - r)⁻¹ - 1 - r) * Complex.exp (-L)) ((1 + r) * (Complex.exp (-L) - 1 + S))
  have h3 : Y * u ^ 2 ≤ Y ^ 2 * u ^ 2 := by gcongr; nlinarith
  have h4 : 1 * u ^ 2 ≤ Y ^ 2 * u ^ 2 := by gcongr; nlinarith
  refine (mul_le_mul hexp1 (d1.trans (sub_nonneg.1 ?_)) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  nlinarith [mul_nonneg (sq_nonneg Y) (sq_nonneg u)]

end LittExact
