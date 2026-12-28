import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Power series with a weight, and the renewal equation

`W ω f c` says that `∑ |f_j| ω ^ j ≤ c`. `renewal_odd` compares two solutions of `(1 - X + κ) Φ = 1` with
`∑ X ^ n / (1 + K) ^ (n + 1)`, where `K = κ(1)`.
-/

open Finset PowerSeries

namespace LittThreshold

/-- The partial sum of the norms with the weight `ω`. -/
noncomputable def pw (ω : ℝ) (f : PowerSeries ℂ) (N : ℕ) : ℝ := ∑ j ∈ range N, ‖coeff j f‖ * ω ^ j

/-- The weighted norm of `f` is at most `c`. -/
def W (ω : ℝ) (f : PowerSeries ℂ) (c : ℝ) : Prop := ∀ N, pw ω f N ≤ c

variable {ω : ℝ} {f g : PowerSeries ℂ} {c d : ℝ}

theorem pw_nonneg (hω : 0 ≤ ω) (f : PowerSeries ℂ) (N : ℕ) : 0 ≤ pw ω f N :=
  sum_nonneg fun _ _ => by positivity

theorem W.nonneg (h : W ω f c) : 0 ≤ c := by simpa [pw] using h 0

theorem W.mono (h : W ω f c) (hcd : c ≤ d) : W ω f d := fun N => (h N).trans hcd

theorem W.coeff_le (hω : 0 ≤ ω) (h : W ω f c) (n : ℕ) : ‖coeff n f‖ * ω ^ n ≤ c :=
  (single_le_sum (f := fun j => ‖coeff j f‖ * ω ^ j) (fun _ _ => by positivity) (self_mem_range_succ n)).trans (h (n + 1))

theorem pw_add (hω : 0 ≤ ω) (f g : PowerSeries ℂ) (N : ℕ) : pw ω (f + g) N ≤ pw ω f N + pw ω g N := by
  rw [pw, pw, pw, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

theorem pw_mul (hω : 0 ≤ ω) (f g : PowerSeries ℂ) (N : ℕ) : pw ω (f * g) N ≤ pw ω f N * pw ω g N := by
  have h1 : pw ω (f * g) N ≤ ∑ j ∈ range N, ∑ p ∈ antidiagonal j,
      (‖coeff p.1 f‖ * ω ^ p.1) * (‖coeff p.2 g‖ * ω ^ p.2) := by
    refine sum_le_sum fun j _ => ?_
    rw [coeff_mul]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun p hp => le_of_eq ?_
    rw [norm_mul, ← mem_antidiagonal.1 hp, pow_add]; ring
  refine h1.trans ?_
  rw [pw, pw, sum_mul_sum, ← sum_product', sum_sigma']
  have hinj : Set.InjOn (fun x : (_ : ℕ) × (ℕ × ℕ) => x.2) ((range N).sigma fun j => antidiagonal j) := by
    rintro ⟨j, p⟩ h ⟨j', p'⟩ h' (he : p = p')
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, mem_antidiagonal] at h h'
    subst he
    have : j = j' := by omega
    subst this; rfl
  rw [← sum_image (f := fun p : ℕ × ℕ => (‖coeff p.1 f‖ * ω ^ p.1) * (‖coeff p.2 g‖ * ω ^ p.2)) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => by positivity
  intro p hp
  obtain ⟨⟨j, p'⟩, h, rfl⟩ := mem_image.1 hp
  simp only [mem_sigma, mem_range, mem_antidiagonal] at h
  simp only [mem_product, mem_range]; omega

theorem W.add (hω : 0 ≤ ω) (h : W ω f c) (h' : W ω g d) : W ω (f + g) (c + d) := fun N =>
  (pw_add hω f g N).trans (add_le_add (h N) (h' N))

theorem W.neg (h : W ω f c) : W ω (-f) c := fun N => by simpa [pw] using h N

theorem W.sub (hω : 0 ≤ ω) (h : W ω f c) (h' : W ω g d) : W ω (f - g) (c + d) := by
  rw [sub_eq_add_neg]; exact h.add hω h'.neg

theorem W.mul (hω : 0 ≤ ω) (h : W ω f c) (h' : W ω g d) : W ω (f * g) (c * d) := fun N =>
  (pw_mul hω f g N).trans (mul_le_mul (h N) (h' N) (pw_nonneg hω g N) h.nonneg)

theorem W.C (a : ℂ) : W ω (PowerSeries.C a) ‖a‖ := by
  intro N
  cases N with
  | zero => simp [pw]
  | succ N =>
    rw [pw, sum_range_succ', sum_eq_zero fun j _ => by simp]
    simp

theorem W.one : W ω 1 1 := by simpa using W.C (ω := ω) 1

theorem W.X_pow (hω : 0 ≤ ω) (k : ℕ) : W ω (X ^ k) (ω ^ k) := by
  intro N
  calc pw ω (X ^ k) N ≤ ∑ j ∈ range N, if j = k then ω ^ k else 0 := by
        refine sum_le_sum fun j _ => ?_
        rw [coeff_X_pow]
        split_ifs with h
        · subst h; simp
        · simp
    _ ≤ ω ^ k := by
        rw [sum_ite_eq']
        split_ifs
        · exact le_rfl
        · positivity

/-- The inverse of `1 + h`, when `h` is small. -/
theorem W.inv (hω : 0 ≤ ω) {h : PowerSeries ℂ} (hh : W ω h (1 / 2)) (hf : (1 + h) * f = 1) : W ω f 2 := by
  intro N
  have h1 : f = 1 + -(h * f) := by linear_combination hf
  have h2 : pw ω f N ≤ 1 + pw ω (h * f) N := by
    conv_lhs => rw [h1]
    refine (pw_add hω _ _ N).trans (add_le_add (W.one N) (le_of_eq ?_))
    simp [pw]
  have h3 := (pw_mul hω h f N).trans (mul_le_mul_of_nonneg_right (hh N) (pw_nonneg hω f N))
  linarith

theorem W.inv_sub (hω : 0 ≤ ω) {h : PowerSeries ℂ} (hh : W ω h c) (hc : c ≤ 1 / 2) (hf : (1 + h) * f = 1) :
    W ω (f - 1) (2 * c) := by
  have h1 : f - 1 = -(h * f) := by linear_combination hf
  rw [h1, mul_comm 2 c]
  exact (hh.mul hω ((hh.mono hc).inv hω hf)).neg

/-- A bound for each coefficient times a bound for the sum. -/
theorem sup_mul (hω : 0 ≤ ω) (hf : ∀ n, ‖coeff n f‖ * ω ^ n ≤ c) (hg : W ω g d) (n : ℕ) :
    ‖coeff n (f * g)‖ * ω ^ n ≤ c * d := by
  have hc : 0 ≤ c := (by positivity : (0:ℝ) ≤ ‖coeff 0 f‖ * ω ^ 0).trans (hf 0)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul, ← sum_range_reflect]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg (n + 1)) hc)
  rw [pw, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj := mem_range.1 hj
  rw [norm_mul, show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]
  calc _ = (‖coeff (n - j) f‖ * ω ^ (n - j)) * (‖coeff j g‖ * ω ^ j) := by
        conv_lhs => rw [show n = (n - j) + j by omega, pow_add]
        rw [show n - j + j - j = n - j by omega]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hf _) (by positivity)

/-- `∑ X ^ n / (1 + K) ^ (n + 1)`. -/
noncomputable def geoS (K : ℂ) : PowerSeries ℂ := mk fun n => ((1 + K)⁻¹) ^ (n + 1)

theorem geoS_mul {K : ℂ} (h : 1 + K ≠ 0) : (1 - X + PowerSeries.C K) * geoS K = 1 := by
  have : (1 - X + PowerSeries.C K : PowerSeries ℂ) = PowerSeries.C (1 + K) - X := by rw [map_add, map_one]; ring
  rw [this]
  ext n
  cases n with
  | zero => simp [sub_mul, geoS, h]
  | succ n =>
    simp only [sub_mul, map_sub, coeff_C_mul, coeff_succ_X_mul, geoS, coeff_mk, coeff_one, Nat.succ_ne_zero, if_false]
    rw [pow_succ' _ (n + 1), ← mul_assoc, mul_inv_cancel₀ h]; ring

variable {b : ℝ} {K : ℂ}

theorem norm_one_add (hK : 2 * b ≤ K.re) : 1 + 2 * b ≤ ‖1 + K‖ :=
  calc 1 + 2 * b ≤ (1 + K).re := by simp [hK]
    _ ≤ _ := Complex.re_le_norm _

theorem geoS_coeff (hb : 0 < b) (hK : 2 * b ≤ K.re) (n : ℕ) :
    ‖coeff n (geoS K)‖ * (1 + b) ^ n ≤ (1 + 2 * b)⁻¹ * ((1 + b) / (1 + 2 * b)) ^ n := by
  have h := norm_one_add hK
  have h1 : ‖(1 + K)⁻¹‖ ≤ (1 + 2 * b)⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ (by linarith) h
  rw [geoS, coeff_mk, norm_pow, div_pow, pow_succ]
  calc ‖(1 + K)⁻¹‖ ^ n * ‖(1 + K)⁻¹‖ * (1 + b) ^ n
      ≤ ((1 + 2 * b)⁻¹) ^ n * (1 + 2 * b)⁻¹ * (1 + b) ^ n := by gcongr
    _ = _ := by rw [inv_pow]; field_simp

theorem geoS_sup (hb : 0 < b) (hK : 2 * b ≤ K.re) (n : ℕ) : ‖coeff n (geoS K)‖ * (1 + b) ^ n ≤ 1 := by
  refine (geoS_coeff hb hK n).trans ?_
  have h1 : (1 + 2 * b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : ((1 + b) / (1 + 2 * b)) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one (by linarith)]; linarith)
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = 1 := one_mul 1

theorem geoS_W (hb : 0 < b) (hK : 2 * b ≤ K.re) : W (1 + b) (geoS K) (1 / b) := by
  intro N
  have hr0 : 0 ≤ (1 + b) / (1 + 2 * b) := by positivity
  have hr1 : (1 + b) / (1 + 2 * b) < 1 := by rw [div_lt_one (by linarith)]; linarith
  calc pw (1 + b) (geoS K) N ≤ ∑ n ∈ range N, (1 + 2 * b)⁻¹ * ((1 + b) / (1 + 2 * b)) ^ n :=
        sum_le_sum fun n _ => geoS_coeff hb hK n
    _ ≤ (1 + 2 * b)⁻¹ * (1 - (1 + b) / (1 + 2 * b))⁻¹ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun _ _ => by positivity
    _ = 1 / b := by
        have : 1 - (1 + b) / (1 + 2 * b) = b / (1 + 2 * b) := by field_simp; ring
        rw [this, inv_div]; field_simp

/-- What is known of a renewal equation `(1 - X + κ) Φ = 1`: `κ = K - (1 - X) R`. -/
structure Renewal (b M η : ℝ) (K : ℂ) (R Φ : PowerSeries ℂ) : Prop where
  re : 2 * b ≤ K.re
  norm : ‖K‖ ≤ M * b
  tail : W (1 + b) R η
  eq : (1 - X + (PowerSeries.C K - (1 - X) * R)) * Φ = 1

theorem Renewal.factor {M η : ℝ} {R Φ : PowerSeries ℂ} (hb : 0 < b) (h : Renewal b M η K R Φ)
    (hη : (1 + M) * η ≤ 1 / 2) :
    W (1 + b) (1 - PowerSeries.C K * geoS K) (1 + M) ∧
    ∃ N, Φ = geoS K * N ∧ W (1 + b) N 2 ∧ W (1 + b) (N - 1) (2 * ((1 + M) * η)) := by
  have hω : (0:ℝ) ≤ 1 + b := by linarith
  have h1K : 1 + K ≠ 0 := fun h0 => by
    have := norm_one_add h.re
    rw [h0, norm_zero] at this; linarith
  have hG := geoS_mul h1K
  have hKG : W (1 + b) (1 - PowerSeries.C K * geoS K) (1 + M) := by
    refine W.one.sub hω (((W.C K).mul hω (geoS_W hb h.re)).mono ?_)
    rw [mul_one_div, div_le_iff₀ hb]; exact h.norm
  have hh : W (1 + b) (-((1 - PowerSeries.C K * geoS K) * R)) ((1 + M) * η) := (hKG.mul hω h.tail).neg
  have hN : (1 + -((1 - PowerSeries.C K * geoS K) * R)) * ((1 - X + PowerSeries.C K) * Φ) = 1 := by
    have e := h.eq
    linear_combination e + (PowerSeries.C K * R * Φ) * hG
  refine ⟨hKG, (1 - X + PowerSeries.C K) * Φ, ?_, (hh.mono hη).inv hω hN, hh.inv_sub hω hη hN⟩
  linear_combination (-Φ) * hG

/-- The odd part of the solution of the renewal equation. -/
theorem renewal_odd {M η θ : ℝ} {K₁ K₂ : ℂ} {R₁ R₂ Φ₁ Φ₂ : PowerSeries ℂ} (hb : 0 < b)
    (h₁ : Renewal b M η K₁ R₁ Φ₁) (h₂ : Renewal b M η K₂ R₂ Φ₂) (hη : (1 + M) * η ≤ 1 / 2)
    (hθ : W (1 + b) (R₁ - R₂) θ) (n : ℕ) :
    ‖(coeff n Φ₁ - coeff n Φ₂) - (((1 + K₁)⁻¹) ^ (n + 1) - ((1 + K₂)⁻¹) ^ (n + 1))‖ * (1 + b) ^ n ≤
      6 * (1 + M) * η * (‖K₁ - K₂‖ / b) + 4 * (1 + M) * θ := by
  have hω : (0:ℝ) ≤ 1 + b := by linarith
  obtain ⟨hK₁, N₁, e₁, n₁, m₁⟩ := h₁.factor hb hη
  obtain ⟨hK₂, N₂, e₂, n₂, m₂⟩ := h₂.factor hb hη
  have h1K : ∀ {K : ℂ}, 2 * b ≤ K.re → 1 + K ≠ 0 := fun h h0 => by
    have := norm_one_add h
    rw [h0, norm_zero] at this; linarith
  have g₁ := geoS_mul (h1K h₁.re)
  have g₂ := geoS_mul (h1K h₂.re)
  set G₁ := geoS K₁
  set G₂ := geoS K₂
  set D := K₁ - K₂ with hD
  have key : (Φ₁ - Φ₂) - (G₁ - G₂) = G₁ * (G₂ * (PowerSeries.C D * (-((N₁ - 1) * N₂) - (N₂ - 1)))) +
      G₂ * ((1 - PowerSeries.C K₁ * G₁) * ((R₁ - R₂) * (N₁ * N₂))) := by
    have k1 : Φ₁ - Φ₂ = -((PowerSeries.C K₁ - (1 - X) * R₁) - (PowerSeries.C K₂ - (1 - X) * R₂)) * Φ₁ * Φ₂ := by
      linear_combination (Φ₂) * h₁.eq - (Φ₁) * h₂.eq
    have k2 : G₁ - G₂ = -(PowerSeries.C K₁ - PowerSeries.C K₂) * G₁ * G₂ := by
      linear_combination G₂ * g₁ - G₁ * g₂
    have k3 : (1 - X) * G₁ = 1 - PowerSeries.C K₁ * G₁ := by linear_combination g₁
    rw [k1, k2, ← k3, hD, map_sub, e₁, e₂]
    ring
  have hN : W (1 + b) (-((N₁ - 1) * N₂) - (N₂ - 1)) (6 * ((1 + M) * η)) :=
    (((m₁.mul hω n₂).neg).sub hω m₂).mono (by linarith)
  have t1 := sup_mul hω (geoS_sup hb h₁.re) ((geoS_W hb h₂.re).mul hω ((W.C D).mul hω hN)) n
  have t2 := sup_mul hω (geoS_sup hb h₂.re) (hK₁.mul hω (hθ.mul hω (n₁.mul hω n₂))) n
  have hc : (coeff n Φ₁ - coeff n Φ₂) - (((1 + K₁)⁻¹) ^ (n + 1) - ((1 + K₂)⁻¹) ^ (n + 1)) =
      coeff n ((Φ₁ - Φ₂) - (G₁ - G₂)) := by
    simp [G₁, G₂, geoS]
  rw [hc, key, map_add]
  calc _ ≤ (‖coeff n (G₁ * (G₂ * (PowerSeries.C D * (-((N₁ - 1) * N₂) - (N₂ - 1)))))‖ +
        ‖coeff n (G₂ * ((1 - PowerSeries.C K₁ * G₁) * ((R₁ - R₂) * (N₁ * N₂))))‖) * (1 + b) ^ n :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
    _ ≤ 1 * (1 / b * (‖D‖ * (6 * ((1 + M) * η)))) + 1 * ((1 + M) * (θ * (2 * 2))) := by
        rw [add_mul]; exact add_le_add t1 t2
    _ = _ := by ring

end LittThreshold
