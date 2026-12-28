import ZeilbergerUnfairBet.Threshold.Approx

/-!
# The second term of the solution of the renewal equation
-/

open Finset PowerSeries

namespace LittExact

open LittThreshold

theorem W_weight {ω ω' : ℝ} {f : PowerSeries ℂ} {c : ℝ} (h0 : 0 ≤ ω) (h : ω ≤ ω') (hf : W ω' f c) : W ω f c := fun N =>
  (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h _) (norm_nonneg _)).trans (hf N)

/-- The solution of `(1 - X + K - (1 - X) R) Φ = 1` to second order, when `(1 - X) R₂ = R(1) - R`. -/
theorem second {b M s θ : ℝ} {K r : ℂ} {R R₂ Φ : PowerSeries ℂ} (hb : 0 < b) (hb1 : b ≤ 1) (hbs : b ≤ s) (hM : 1 ≤ M)
    (hre : 2 * b ≤ K.re) (hK : ‖K‖ ≤ M * b) (hr : ‖r‖ ≤ 1 / (4 * M)) (hR : (1 - X) * R₂ = C r - R)
    (hW : W (1 + s) R₂ θ) (hθ : 60 * M * θ ≤ 1) (heq : (1 - X + (C K - (1 - X) * R)) * Φ = 1) (n : ℕ) :
    ‖coeff n Φ - (1 - r)⁻¹ * ((1 + K / (1 - r))⁻¹) ^ (n + 1)‖ ≤
      10 ^ 5 * M ^ 3 * (θ / (1 + s) ^ n + ‖K‖ * θ + θ ^ 2) := by
  have hM0 : 0 < M := by linarith
  have hθ0 : 0 ≤ θ := hW.nonneg
  have hr1 : ‖r‖ ≤ 1 / 4 := hr.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hrM : ‖r‖ * (4 * M) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hr
  set lam : ℂ := 1 - r with hlam
  have hl1 : 3 / 4 ≤ ‖lam‖ := by
    have := norm_sub_norm_le (1:ℂ) r
    rw [norm_one] at this; linarith
  have hl0 : lam ≠ 0 := fun h => by rw [h, norm_zero] at hl1; linarith
  have hli : ‖lam⁻¹‖ ≤ 4 / 3 := by
    rw [norm_inv]; exact (inv_anti₀ (by norm_num) hl1).trans (by norm_num)
  set K' := K / lam with hK'
  have hKK : ‖K'‖ ≤ 4 / 3 * ‖K‖ := by
    rw [hK', div_eq_mul_inv, norm_mul, mul_comm]; gcongr
  have hd : K' - K = K * r * lam⁻¹ := by
    have e := mul_inv_cancel₀ hl0
    rw [hK', div_eq_mul_inv]; linear_combination K * e - K * lam⁻¹ * hlam
  have hdn : ‖K' - K‖ ≤ b := by
    rw [hd, norm_mul, norm_mul]
    calc ‖K‖ * ‖r‖ * ‖lam⁻¹‖ ≤ (M * b) * ‖r‖ * (4 / 3) := by gcongr
      _ = (‖r‖ * (4 * M)) * b / 3 := by ring
      _ ≤ 1 * b / 3 := by gcongr
      _ ≤ b := by linarith
  have hre' : 2 * (b / 2) ≤ K'.re := by
    have h1 := (Complex.abs_re_le_norm (K' - K)).trans hdn
    rw [Complex.sub_re, abs_le] at h1; linarith [h1.1]
  have hb2 : 0 < b / 2 := by linarith
  have hω : (0:ℝ) ≤ 1 + b / 2 := by linarith
  have h1K : 1 + K' ≠ 0 := fun h0 => by
    have := norm_one_add hre'
    rw [h0, norm_zero] at this; linarith
  set g := geoS K' with hg
  have hG : (1 - X + C K') * g = 1 := geoS_mul h1K
  have hgW : W (1 + b / 2) g (1 / (b / 2)) := geoS_W hb2 hre'
  have hK'b : ‖K'‖ * (1 / (b / 2)) ≤ 3 * M := by
    rw [mul_one_div, div_le_iff₀ hb2]; nlinarith
  set P : PowerSeries ℂ := 1 - C K' * g with hP
  have hPX : P = (1 - X) * g := by rw [hP]; linear_combination -hG
  have hPW : W (1 + b / 2) P (4 * M) := (W.one.sub hω (((W.C K').mul hω hgW).mono hK'b)).mono (by linarith)
  have hR2 : W (1 + b / 2) R₂ θ := W_weight hω (by linarith) hW
  have hX : W (1 + b / 2) (1 - X : PowerSeries ℂ) 3 := by
    refine (W.one.sub hω (by simpa using W.X_pow hω 1)).mono ?_
    linarith
  set Z : PowerSeries ℂ := C lam⁻¹ * ((1 - X) * P * R₂) with hZ
  have hZW : W (1 + b / 2) Z (16 * M * θ) :=
    ((W.C _).mul hω ((hX.mul hω hPW).mul hω hR2)).mono (by
      calc ‖lam⁻¹‖ * (3 * (4 * M) * θ) ≤ 4 / 3 * (3 * (4 * M) * θ) := by gcongr
        _ = _ := by ring)
  have hlC : C lam * C lam⁻¹ = (1 : PowerSeries ℂ) := by rw [← map_mul, mul_inv_cancel₀ hl0, map_one]
  have hCK : C lam * C K' = (C K : PowerSeries ℂ) := by rw [← map_mul, hK']; congr 1; field_simp
  have hCl : (C lam : PowerSeries ℂ) = 1 - C r := by rw [hlam, map_sub, map_one]
  set N : PowerSeries ℂ := C lam * ((1 - X + C K') * Φ) with hNd
  have hN : (1 + Z) * N = 1 := by
    have e1 : (1 + Z) * N = (C lam * (1 - X + C K') + (C lam * C lam⁻¹) * ((1 - X) * ((1 - X + C K') * P) * R₂)) * Φ := by
      rw [hZ, hNd]; ring
    have e2 : (1 - X + C K') * P = 1 - X := by rw [hPX]; linear_combination (1 - X) * hG
    rw [e1, e2, hlC]
    refine Eq.trans ?_ heq
    linear_combination Φ * (1 - X) * hR + Φ * hCK + Φ * (1 - X) * hCl
  have hN2 : W (1 + b / 2) N 2 := (hZW.mono (by linarith)).inv hω hN
  have hΦ : Φ = C lam⁻¹ * (g * N) := by
    rw [hNd]; linear_combination (-(C lam * C lam⁻¹) * Φ) * hG - Φ * hlC
  have hNe : N = 1 - Z + Z * Z * N := by linear_combination (1 - Z) * hN
  have hmain : Φ - C lam⁻¹ * g = -(C lam⁻¹ * C lam⁻¹ * (R₂ - C (2 * K') * (g * R₂) + C (K' ^ 2) * (g * (g * R₂)))) +
      C lam⁻¹ * C lam⁻¹ * C lam⁻¹ * (P * P * P * (1 - X) * (R₂ * R₂) * N) := by
    have e1 : g * Z = C lam⁻¹ * (P * P * R₂) := by rw [hZ, hPX]; ring
    have e2 : g * Z * Z = C lam⁻¹ * C lam⁻¹ * (P * P * P * (1 - X) * (R₂ * R₂)) := by rw [e1, hZ]; ring
    have e3 : P * P * R₂ = R₂ - C (2 * K') * (g * R₂) + C (K' ^ 2) * (g * (g * R₂)) := by
      rw [hP, map_mul, map_pow, map_ofNat]; ring
    linear_combination hΦ + (C lam⁻¹ * g) * hNe - C lam⁻¹ * e1 + (C lam⁻¹ * N) * e2 - (C lam⁻¹ * C lam⁻¹) * e3
  have hcoef : coeff n Φ - (1 - r)⁻¹ * ((1 + K / (1 - r))⁻¹) ^ (n + 1) = coeff n (Φ - C lam⁻¹ * g) := by
    rw [map_sub, coeff_C_mul, hg, geoS, coeff_mk]
  have one_pow : (1:ℝ) ≤ (1 + b / 2) ^ n := one_le_pow₀ (by linarith)
  have drop : ∀ (f : PowerSeries ℂ) (c : ℝ), ‖coeff n f‖ * (1 + b / 2) ^ n ≤ c → ‖coeff n f‖ ≤ c := fun f c h =>
    (le_mul_of_one_le_right (norm_nonneg _) one_pow).trans h
  have t1 : ‖coeff n R₂‖ ≤ θ / (1 + s) ^ n := by
    rw [le_div_iff₀ (by have : 0 < 1 + s := by linarith
                        positivity)]
    exact hW.coeff_le (by linarith) n
  have hsup : ∀ m, ‖coeff m g‖ * (1 + b / 2) ^ m ≤ 1 := geoS_sup hb2 hre'
  have t2 : ‖coeff n (g * R₂)‖ ≤ θ := drop _ _ (by simpa using sup_mul hω hsup hR2 n)
  have t3 : ‖coeff n (g * (g * R₂))‖ ≤ 1 / (b / 2) * θ :=
    drop _ _ (by simpa using sup_mul hω hsup (hgW.mul hω hR2) n)
  have t4 : ‖coeff n (P * P * P * (1 - X) * (R₂ * R₂) * N)‖ ≤ 4 * M * (4 * M) * (4 * M) * 3 * (θ * θ) * 2 :=
    drop _ _ (((((((hPW.mul hω hPW).mul hω hPW).mul hω hX).mul hω (hR2.mul hω hR2)).mul hω hN2)).coeff_le hω n)
  have hK0 := norm_nonneg K
  have hK'0 := norm_nonneg K'
  rw [hcoef, hmain]
  have e5 : (C lam⁻¹ * C lam⁻¹ : PowerSeries ℂ) = C (lam⁻¹ * lam⁻¹) := by rw [map_mul]
  have e6 : (C (lam⁻¹ * lam⁻¹) * C lam⁻¹ : PowerSeries ℂ) = C (lam⁻¹ * lam⁻¹ * lam⁻¹) := by simp only [map_mul]
  rw [e5, e6]
  simp only [map_add, map_sub, map_neg, coeff_C_mul]
  have a1 : ‖2 * K' * coeff n (g * R₂)‖ ≤ 3 * ‖K‖ * θ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    calc 2 * ‖K'‖ * ‖coeff n (g * R₂)‖ ≤ 2 * (4 / 3 * ‖K‖) * θ := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hK0 hθ0]
  have a2 : ‖K' ^ 2 * coeff n (g * (g * R₂))‖ ≤ 4 * M * ‖K‖ * θ := by
    rw [norm_mul, norm_pow]
    calc ‖K'‖ ^ 2 * ‖coeff n (g * (g * R₂))‖ ≤ ‖K'‖ ^ 2 * (1 / (b / 2) * θ) := by gcongr
      _ = ‖K'‖ * (‖K'‖ * (1 / (b / 2))) * θ := by ring
      _ ≤ (4 / 3 * ‖K‖) * (3 * M) * θ := by gcongr
      _ = _ := by ring
  have hl2 : ‖lam⁻¹ * lam⁻¹‖ ≤ 2 := by
    rw [norm_mul]; nlinarith [norm_nonneg lam⁻¹]
  have hl3 : ‖lam⁻¹ * lam⁻¹ * lam⁻¹‖ ≤ 3 := by
    rw [norm_mul]; nlinarith [norm_nonneg lam⁻¹, norm_nonneg (lam⁻¹ * lam⁻¹)]
  have b1 : ‖lam⁻¹ * lam⁻¹ * (coeff n R₂ - 2 * K' * coeff n (g * R₂) + K' ^ 2 * coeff n (g * (g * R₂)))‖ ≤
      2 * (θ / (1 + s) ^ n + 3 * ‖K‖ * θ + 4 * M * ‖K‖ * θ) := by
    rw [norm_mul]
    exact mul_le_mul hl2 ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add t1 a1)) a2)) (norm_nonneg _) (by norm_num)
  have b2 : ‖lam⁻¹ * lam⁻¹ * lam⁻¹ * coeff n (P * P * P * (1 - X) * (R₂ * R₂) * N)‖ ≤
      3 * (4 * M * (4 * M) * (4 * M) * 3 * (θ * θ) * 2) := by
    rw [norm_mul]; exact mul_le_mul hl3 t4 (norm_nonneg _) (by norm_num)
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  refine (add_le_add b1 b2).trans ?_
  have hT : 0 ≤ θ / (1 + s) ^ n := by have : 0 < 1 + s := by linarith
                                      positivity
  have hKθ : 0 ≤ ‖K‖ * θ := by positivity
  have m1 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  have m2 : M ≤ M ^ 3 := by nlinarith [mul_nonneg hM0.le (sq_nonneg (M - 1)), sq_nonneg M]
  have c1 : 2 * (θ / (1 + s) ^ n) ≤ 10 ^ 5 * M ^ 3 * (θ / (1 + s) ^ n) := by gcongr; linarith
  have c2 : 2 * (3 * ‖K‖ * θ + 4 * M * ‖K‖ * θ) ≤ 10 ^ 5 * M ^ 3 * (‖K‖ * θ) := by
    have : 2 * (3 * ‖K‖ * θ + 4 * M * ‖K‖ * θ) = (6 + 8 * M) * (‖K‖ * θ) := by ring
    rw [this]; gcongr; linarith
  have c3 : 3 * (4 * M * (4 * M) * (4 * M) * 3 * (θ * θ) * 2) ≤ 10 ^ 5 * M ^ 3 * θ ^ 2 := by
    have : 3 * (4 * M * (4 * M) * (4 * M) * 3 * (θ * θ) * 2) = 1152 * M ^ 3 * θ ^ 2 := by ring
    rw [this]; gcongr; norm_num
  linarith

end LittExact
