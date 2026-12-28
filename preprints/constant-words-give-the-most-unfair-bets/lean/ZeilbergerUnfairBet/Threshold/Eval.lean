import ZeilbergerUnfairBet.Threshold.Weights

/-!
# The value at `X = 1`, and the tail of a series
-/

open Finset PowerSeries

namespace LittThreshold

/-- The value of the series at `1`. -/
noncomputable def ev (f : PowerSeries ℂ) : ℂ := ∑' j, coeff j f

/-- `(f(1) - f(X)) / (1 - X)`. -/
noncomputable def tl (f : PowerSeries ℂ) : PowerSeries ℂ := mk fun i => ∑' j, coeff (j + (i + 1)) f

variable {ρ ω : ℝ} {f g : PowerSeries ℂ} {c d : ℝ}

theorem W.summable (hρ : 1 ≤ ρ) (h : W ρ f c) : Summable fun j => ‖coeff j f‖ :=
  summable_of_sum_range_le (fun _ => norm_nonneg _) fun N => (sum_le_sum fun j _ =>
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hρ)).trans (h N)

theorem W.summable' (hρ : 1 ≤ ρ) (h : W ρ f c) : Summable fun j => coeff j f := (h.summable hρ).of_norm

theorem W.norm_ev (hρ : 1 ≤ ρ) (h : W ρ f c) : ‖ev f‖ ≤ c :=
  (norm_tsum_le_tsum_norm (h.summable hρ)).trans <| (h.summable hρ).tsum_le_of_sum_range_le fun N =>
    (sum_le_sum fun j _ => le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hρ)).trans (h N)

theorem ev_add (hρ : 1 ≤ ρ) (hf : W ρ f c) (hg : W ρ g d) : ev (f + g) = ev f + ev g := by
  simp only [ev, map_add]; exact (hf.summable' hρ).tsum_add (hg.summable' hρ)

theorem ev_sub (hρ : 1 ≤ ρ) (hf : W ρ f c) (hg : W ρ g d) : ev (f - g) = ev f - ev g := by
  simp only [ev, map_sub]; exact (hf.summable' hρ).tsum_sub (hg.summable' hρ)

theorem ev_mul (hρ : 1 ≤ ρ) (hf : W ρ f c) (hg : W ρ g d) : ev (f * g) = ev f * ev g := by
  simp only [ev]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf.summable hρ) (hg.summable hρ)]
  exact tsum_congr fun n => coeff_mul _ _ _

theorem ev_C (a : ℂ) : ev (C a) = a := by
  rw [ev, tsum_eq_single 0 fun n hn => by rw [coeff_C, if_neg hn]]
  simp

theorem ev_one : ev 1 = 1 := by simpa using ev_C 1

theorem tl_mul (hρ : 1 ≤ ρ) (h : W ρ f c) : (1 - X) * tl f = C (ev f) - f := by
  have hs := h.summable' hρ
  have hstep : ∀ i, ∑' j, coeff (j + i) f = coeff i f + ∑' j, coeff (j + (i + 1)) f := by
    intro i
    have := ((summable_nat_add_iff i).2 hs).tsum_eq_zero_add
    simp only [zero_add] at this
    rw [this]
    congr 1
    exact tsum_congr fun j => by rw [show j + 1 + i = j + (i + 1) by ring]
  ext n
  cases n with
  | zero =>
    have := hstep 0
    simp only [add_zero] at this
    simp only [sub_mul, one_mul, map_sub, tl, coeff_mk, coeff_zero_X_mul, sub_zero, coeff_C, if_true, ev]
    rw [this]; ring
  | succ n =>
    simp only [sub_mul, one_mul, map_sub, tl, coeff_mk, coeff_succ_X_mul, coeff_C, Nat.succ_ne_zero, if_false, zero_sub]
    rw [hstep (n + 1)]; ring

theorem tl_sub (hρ : 1 ≤ ρ) (hf : W ρ f c) (hg : W ρ g d) : tl (f - g) = tl f - tl g := by
  ext n
  simp only [tl, coeff_mk, map_sub]
  exact ((summable_nat_add_iff _).2 (hf.summable' hρ)).tsum_sub ((summable_nat_add_iff _).2 (hg.summable' hρ))

theorem tl_W (hω : 0 ≤ ω) (hρ : 1 ≤ ρ) (hωρ : ω < ρ) (h : W ρ f c) : W ω (tl f) (c / (ρ - ω)) := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : ∀ i, ‖coeff i (tl f)‖ ≤ c / ρ ^ (i + 1) := by
    intro i
    have hs := (summable_nat_add_iff (i + 1)).2 (h.summable hρ)
    rw [tl, coeff_mk]
    refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_range_le fun N => ?_)
    rw [le_div_iff₀ (by positivity), sum_mul]
    refine le_trans ?_ (h (i + 1 + N))
    rw [pw, sum_range_add]
    refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity))
    refine sum_le_sum fun j _ => ?_
    rw [Nat.add_comm j (i + 1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (Nat.le_add_right _ _)) (norm_nonneg _)
  intro N
  have hr0 : 0 ≤ ω / ρ := by positivity
  have hr1 : ω / ρ < 1 := (div_lt_one hρ0).2 hωρ
  calc pw ω (tl f) N ≤ ∑ i ∈ range N, c / ρ * (ω / ρ) ^ i := by
        refine sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (h1 i) (by positivity)).trans (le_of_eq ?_)
        rw [div_pow, pow_succ]; field_simp
    _ ≤ c / ρ * (1 - ω / ρ)⁻¹ := by
        rw [← mul_sum, ← tsum_geometric_of_lt_one hr0 hr1]
        exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun _ _ => by positivity)
          (div_nonneg h.nonneg hρ0.le)
    _ = _ := by
        have : ρ - ω ≠ 0 := by linarith
        have h2 : 1 - ω / ρ = (ρ - ω) / ρ := by field_simp
        rw [h2, inv_div]; field_simp

/-- The tail of `a X ^ l f`. -/
noncomputable def shiftTl (a : ℂ) (l : ℕ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  C a * (C (ev f) * ∑ i ∈ range l, X ^ i + X ^ l * tl f)

theorem shiftTl_eq (hρ : 1 ≤ ρ) (h : W ρ f c) (a : ℂ) (l : ℕ) :
    C (a * ev f) - (1 - X) * shiftTl a l f = C a * X ^ l * f := by
  have h1 := tl_mul hρ h
  have h2 : (1 - X : PowerSeries ℂ) * ∑ i ∈ range l, X ^ i = 1 - X ^ l := mul_neg_geom_sum X l
  rw [shiftTl, map_mul]
  linear_combination (-(C a * X ^ l)) * h1 - (C a * C (ev f)) * h2

theorem shiftTl_sub (hρ : 1 ≤ ρ) (hf : W ρ f c) (hg : W ρ g d) (a : ℂ) (l : ℕ) :
    shiftTl a l f - shiftTl a l g = shiftTl a l (f - g) := by
  rw [shiftTl, shiftTl, shiftTl, tl_sub hρ hf hg, ev_sub hρ hf hg, map_sub]; ring

theorem shiftTl_W (hω : 1 ≤ ω) (hωρ : ω + 1 / 4 ≤ ρ) (h : W ρ f c) (a : ℂ) (l : ℕ) :
    W ω (shiftTl a l f) (‖a‖ * (c * (l + 4) * ω ^ l)) := by
  have hω0 : 0 ≤ ω := by linarith
  have hρ : 1 ≤ ρ := by linarith
  have h1 : W ω (∑ i ∈ range l, X ^ i) (l * ω ^ l) := by
    have : ∀ k ≤ l, W ω (∑ i ∈ range k, X ^ i) (k * ω ^ l) := by
      intro k
      induction k with
      | zero => intro _; simpa [W, pw] using fun _ : ℕ => (0:ℝ).le_refl
      | succ k ih =>
        intro hk
        rw [sum_range_succ]
        refine ((ih (by omega)).add hω0 ((W.X_pow hω0 k).mono (pow_le_pow_right₀ hω (show k ≤ l by omega)))).mono ?_
        push_cast; linarith
    exact this l le_rfl
  have h2 := tl_W hω0 hρ (by linarith) h
  refine (W.C a).mul hω0 (((((W.C _).mono (h.norm_ev hρ)).mul hω0 h1).add hω0 ((W.X_pow hω0 l).mul hω0 h2)).mono ?_)
  have h3 : c / (ρ - ω) ≤ 4 * c := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [h.nonneg]
  have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ω ^ l)
  linarith

end LittThreshold
