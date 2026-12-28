import ZeilbergerUnfairBet.Threshold.Series
import ZeilbergerUnfairBet.Threshold.Eval

/-!
# The series `H` has an inverse, with a bound that does not depend on the words

The weight is `3 q / 4`, so that `(X / q) ^ s` has norm `(3 / 4) ^ s`.
-/

open Finset PowerSeries

namespace LittThreshold

/-- `1 / (1 + h)` when the norm of `h` is less than one. -/
theorem W.inv' {ω : ℝ} (hω : 0 ≤ ω) {h f : PowerSeries ℂ} {c : ℝ} (hh : W ω h c) (hc : c < 1)
    (hf : (1 + h) * f = 1) : W ω f (1 / (1 - c)) := by
  intro N
  have h1 : f = 1 + -(h * f) := by linear_combination hf
  have h2 : pw ω f N ≤ 1 + pw ω (h * f) N := by
    conv_lhs => rw [h1]
    refine (pw_add hω _ _ N).trans (add_le_add (W.one N) (le_of_eq ?_))
    simp [pw]
  have h3 := (pw_mul hω h f N).trans (mul_le_mul_of_nonneg_right (hh N) (pw_nonneg hω f N))
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem exists_inv {f : PowerSeries ℂ} (h : coeff 0 f ≠ 0) : ∃ g, f * g = 1 :=
  ⟨f⁻¹, PowerSeries.mul_inv_cancel f (by simpa using h)⟩

set_option linter.unusedSectionVars false

variable {q : ℕ} [NeZero q]

/-- The weight. -/
noncomputable def wt (q : ℕ) : ℝ := 3 * q / 4

omit [NeZero q] in
theorem wt_nonneg : 0 ≤ wt q := by unfold wt; positivity

theorem inv_pow_mul_wt (s : ℕ) : ‖(q : ℂ)⁻¹ ^ s‖ * wt q ^ s = (3 / 4) ^ s := by
  have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  rw [norm_pow, norm_inv, Complex.norm_natCast, ← mul_pow]
  congr 1; unfold wt; field_simp

/-- A series with coefficients at most `q ^ (-s)`, all zero up to `m`. -/
theorem W_tail (f : PowerSeries ℂ) (m : ℕ) (h0 : ∀ s ≤ m, coeff s f = 0)
    (h1 : ∀ s, ‖coeff s f‖ ≤ ‖(q : ℂ)⁻¹ ^ s‖) : W (wt q) f (4 * (3 / 4) ^ (m + 1)) := by
  intro N
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3 / 4) (by norm_num)).mul_left ((3 / 4 : ℝ) ^ (m + 1))
  have h2 : pw (wt q) f (m + 1 + N) ≤ 4 * (3 / 4) ^ (m + 1) := by
    rw [pw, sum_range_add, sum_eq_zero fun s hs => by
      rw [h0 s (Nat.lt_succ_iff.1 (mem_range.1 hs)), norm_zero, zero_mul], zero_add]
    calc _ ≤ ∑ x ∈ range N, (3 / 4 : ℝ) ^ (m + 1) * (3 / 4) ^ x := by
          refine sum_le_sum fun x _ => ?_
          rw [← pow_add, ← inv_pow_mul_wt (q := q)]
          exact mul_le_mul_of_nonneg_right (h1 _) (pow_nonneg wt_nonneg _)
      _ ≤ ∑' x : ℕ, (3 / 4 : ℝ) ^ (m + 1) * (3 / 4) ^ x := hs.sum_le_tsum _ fun _ _ => by positivity
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  refine le_trans ?_ h2
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _)) fun s _ _ =>
    mul_nonneg (norm_nonneg _) (pow_nonneg wt_nonneg _)

open Classical in
/-- `∑ (X / q) ^ s` over the `s` with the property `r`. -/
noncomputable def setS (q : ℕ) (r : ℕ → Prop) : PowerSeries ℂ := mk fun s => if r s then (q : ℂ)⁻¹ ^ s else 0

theorem setS_W {r : ℕ → Prop} (h : ¬ r 0) : W (wt q) (setS q r) 3 := by
  refine (W_tail (q := q) _ 0 (fun s hs => ?_) fun s => ?_).mono (by norm_num)
  · rw [Nat.le_zero.1 hs, setS, coeff_mk, if_neg h]
  · rw [setS, coeff_mk]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _

open Classical in
theorem setS_sub_W {r r' : ℕ → Prop} (m : ℕ) (h : ∀ s ≤ m, (r s ↔ r' s)) :
    W (wt q) (setS q r - setS q r') (4 * (3 / 4) ^ (m + 1)) := by
  refine W_tail _ m (fun s hs => ?_) fun s => ?_
  · simp only [setS, map_sub, coeff_mk]
    rw [if_congr (h s hs) rfl rfl, sub_self]
  · simp only [setS, map_sub, coeff_mk]
    split_ifs <;> simp

open Classical in
theorem ov_eq (l : ℕ) (u v : ℕ → Fin q) : ov l u v = setS q fun s => (0 < s ∧ s < l) ∧ Shift l u v s := by
  ext s
  simp only [ov, setS, coeff_mk]
  congr

/-- The numbers `a, a + p, a + 2 p, …`. -/
def Cls (p a s : ℕ) : Prop := a ≤ s ∧ p ∣ s - a

/-- `(X / q) ^ p`. -/
noncomputable def yy (q p : ℕ) : PowerSeries ℂ := C ((q : ℂ)⁻¹ ^ p) * X ^ p

theorem yy_W (p : ℕ) : W (wt q) (yy q p) ((3 / 4) ^ p) := by
  rw [← inv_pow_mul_wt (q := q)]
  exact (W.C _).mul wt_nonneg (W.X_pow wt_nonneg p)

open Classical in
theorem cls_mul {p a : ℕ} (hp : 0 < p) (ha : a ≤ p) (ha0 : 0 < a) : (1 - yy q p) * setS q (Cls p a) = yy q a := by
  ext s
  simp only [sub_mul, one_mul, map_sub, yy, mul_assoc, coeff_C_mul, setS, coeff_mk, coeff_X_pow_mul', coeff_X_pow]
  by_cases h1 : p ≤ s
  · rw [if_pos h1]
    by_cases h2 : a ≤ s - p
    · have h3 : (Cls p a s ↔ Cls p a (s - p)) := by
        simp only [Cls, h2, show a ≤ s by omega, true_and]
        rw [show s - a = (s - p - a) + p by omega]
        exact Nat.dvd_add_self_right
      have h4 : s ≠ a := by omega
      rw [if_congr h3 rfl rfl, if_neg h4, mul_zero]
      by_cases h5 : Cls p a (s - p)
      · rw [if_pos h5, if_pos h5, ← pow_add, show p + (s - p) = s by omega, sub_self]
      · rw [if_neg h5, if_neg h5, mul_zero, sub_zero]
    · have h3 : ¬ Cls p a (s - p) := fun h => h2 h.1
      rw [if_neg h3, mul_zero, sub_zero]
      by_cases h4 : s = a
      · subst h4; simp [Cls]
      · have : ¬ Cls p a s := fun h => by
          have h5 := Nat.le_of_dvd (by have := h.1; omega) h.2
          omega
        simp [this, h4]
  · rw [if_neg h1, mul_zero, sub_zero]
    by_cases h4 : s = a
    · subst h4; simp [Cls]
    · have : ¬ Cls p a s := fun h => by
        have h5 := Nat.le_of_dvd (by have := h.1; omega) h.2
        omega
      simp [this, h4]

theorem one_sub_yy_ne {p : ℕ} (hp : 0 < p) : (1 - yy q p) ≠ 0 := fun h => by
  have := congrArg (coeff 0) h
  simp [yy, hp.ne'] at this

theorem norm_hp_neg (τ : ℝ) : ‖hp (-τ)‖ = ‖hp τ‖ := by
  have : hp (-τ) = (starRingEnd ℂ) (hp τ) := by
    simp only [hp, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
    push_cast; ring
  rw [this, Complex.norm_conj]

theorem half_le_norm_hp (τ : ℝ) : 1 / 2 ≤ ‖hp τ‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp [hp]

theorem hp_add (τ : ℝ) : hp τ + hp (-τ) = 1 := by simp only [hp]; push_cast; ring

/-- The inverse of `1 / 2 + i τ + ∑ (X / q) ^ (k p)`; `p = 0` stands for a word without a short period. -/
theorem period_inv (τ : ℝ) (p : ℕ) : ∃ J : PowerSeries ℂ, J * (C (hp τ) + setS q fun s => 0 < s ∧ p ∣ s) = 1 ∧
    W (wt q) J (7 / ‖hp τ‖) := by
  have hc := hp_ne τ
  have hn : 0 < ‖hp τ‖ := norm_pos_iff.2 hc
  have hinv : (C (hp τ)⁻¹ : PowerSeries ℂ) * C (hp τ) = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have hci : W (wt q) (C (hp τ)⁻¹) (1 / ‖hp τ‖) := by simpa using W.C (ω := wt q) (hp τ)⁻¹
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · have h0 : setS q (fun s => 0 < s ∧ 0 ∣ s) = 0 := by
      ext s
      have : ¬ (0 < s ∧ 0 ∣ s) := fun h => by have := zero_dvd_iff.1 h.2; omega
      rw [setS, coeff_mk, if_neg this, map_zero]
    refine ⟨C (hp τ)⁻¹, by rw [h0, add_zero, hinv], hci.mono (div_le_div_of_nonneg_right (by norm_num) hn.le)⟩
  · have hset : setS q (fun s => 0 < s ∧ p ∣ s) = setS q (Cls p p) := by
      have : (fun s => 0 < s ∧ p ∣ s) = Cls p p := by
        ext s
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨Nat.le_of_dvd h1 h2, Nat.dvd_sub h2 dvd_rfl⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, by have := Nat.dvd_add h2 (dvd_refl p); rwa [Nat.sub_add_cancel h1] at this⟩
      rw [this]
    have hG := cls_mul (q := q) hp0 le_rfl hp0
    set G := setS q (Cls p p)
    set z : PowerSeries ℂ := C ((hp τ)⁻¹ * hp (-τ)) * yy q p with hz
    have hzW : W (wt q) z (3 / 4) := by
      refine ((W.C _).mul wt_nonneg (yy_W p)).mono ?_
      rw [norm_mul, norm_inv, norm_hp_neg, inv_mul_cancel₀ hn.ne', one_mul]
      calc (3 / 4 : ℝ) ^ p ≤ (3 / 4) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hp0
        _ = _ := pow_one _
    obtain ⟨e, he⟩ := exists_inv (f := 1 + z) (by simp [hz, yy, hp0.ne'])
    have heW := hzW.inv' wt_nonneg (by norm_num) he
    refine ⟨(1 - yy q p) * (C (hp τ)⁻¹ * e), ?_, ?_⟩
    · rw [hset]
      have h2 : (C (hp τ) : PowerSeries ℂ) + C (hp (-τ)) = 1 := by rw [← map_add, hp_add, map_one]
      have h3 : z = C (hp τ)⁻¹ * C (hp (-τ)) * yy q p := by rw [hz, map_mul]
      rw [h3] at he
      linear_combination (C (hp τ)⁻¹ * e) * hG + he + (e - e * yy q p) * hinv + (-(C (hp τ)⁻¹ * e * yy q p)) * h2 +
        (e * yy q p) * hinv
    · refine ((W.one.sub wt_nonneg (yy_W p)).mul wt_nonneg (hci.mul wt_nonneg heW)).mono ?_
      have : (3 / 4 : ℝ) ^ p ≤ 3 / 4 := by
        calc (3 / 4 : ℝ) ^ p ≤ (3 / 4) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hp0
          _ = _ := pow_one _
      calc (1 + (3 / 4 : ℝ) ^ p) * (1 / ‖hp τ‖ * (1 / (1 - 3 / 4))) ≤ (1 + 3 / 4) * (1 / ‖hp τ‖ * (1 / (1 - 3 / 4))) := by
            gcongr
        _ = _ := by ring

/-- The numbers `s` with `b ∣ s + t` are a class. -/
theorem dvd_iff_cls {b t s : ℕ} (hb : 0 < b) (ht : ¬ b ∣ t) : (0 < s ∧ b ∣ s + t) ↔ Cls b (b - t % b) s := by
  have h1 : t % b < b := Nat.mod_lt _ hb
  have h2 : 0 < t % b := Nat.pos_of_ne_zero fun h => ht (Nat.dvd_of_mod_eq_zero h)
  have h3 : b ∣ s + t ↔ b ∣ s + t % b := by
    conv_lhs => rw [← Nat.div_add_mod t b, show s + (b * (t / b) + t % b) = (s + t % b) + b * (t / b) by ring]
    exact Nat.dvd_add_left (dvd_mul_right _ _)
  rw [h3, Cls]
  constructor
  · rintro ⟨h4, h5⟩
    have h6 := Nat.le_of_dvd (by omega) h5
    refine ⟨by omega, ?_⟩
    rw [show s - (b - t % b) = s + t % b - b by omega]
    exact Nat.dvd_sub h5 dvd_rfl
  · rintro ⟨h4, h5⟩
    refine ⟨by omega, ?_⟩
    rw [show s + t % b = (s - (b - t % b)) + b by omega]
    exact Nat.dvd_add_self_right.2 h5

/-- Two different words have no overlap at a multiple of a common period. -/
theorem not_dvd_overlap {l p k : ℕ} {u v : ℕ → Fin q} (hne : ∃ i < l, u i ≠ v i) (hu : Shift l u u p)
    (hv : Shift l v v p) (hk : Shift l u v k) (hkl : 2 * k ≤ l) : ¬ p ∣ k := by
  rintro ⟨j, rfl⟩
  obtain ⟨i, hi, hne⟩ := hne
  have h1 := shift_mul hu j
  have h2 := shift_mul hv j
  by_cases hik : p * j ≤ i
  · have e1 := hk (i - p * j) (by omega)
    have e2 := h2 (i - p * j) (by omega)
    rw [Nat.sub_add_cancel hik] at e1 e2
    exact hne (e1.trans e2.symm)
  · have e1 := hk i (by omega)
    have e2 := h1 i (by omega)
    exact hne (e2.symm.trans e1)

open Classical in
theorem setS_zero_W {r : ℕ → Prop} (m : ℕ) (h : ∀ s ≤ m, ¬ r s) : W (wt q) (setS q r) (4 * (3 / 4) ^ (m + 1)) := by
  refine W_tail _ m (fun s hs => by rw [setS, coeff_mk, if_neg (h s hs)]) fun s => ?_
  rw [setS, coeff_mk]; split_ifs <;> simp

theorem both_const (τ : ℝ) {b a a' : ℕ} (hb : 0 < b) (ha : 0 < a) (ha' : 0 < a') (haa : a + a' = b) :
    (C (hp τ) + setS q (Cls b b)) * (C (hp (-τ)) + setS q (Cls b b)) - setS q (Cls b a) * setS q (Cls b a') =
      C (hp τ * hp (-τ)) := by
  have e1 := cls_mul (q := q) hb le_rfl hb
  have e2 := cls_mul (q := q) hb (show a ≤ b by omega) ha
  have e3 := cls_mul (q := q) hb (show a' ≤ b by omega) ha'
  have e4 : yy q a * yy q a' = yy q b := by
    simp only [yy]
    rw [← haa, pow_add, pow_add, map_mul]; ring
  have h2 : (C (hp τ) : PowerSeries ℂ) + C (hp (-τ)) = 1 := by rw [← map_add, hp_add, map_one]
  have hne := one_sub_yy_ne (q := q) hb
  refine mul_left_cancel₀ hne (mul_left_cancel₀ hne ?_)
  rw [map_mul]
  set G := setS q (Cls b b)
  set P := setS q (Cls b a)
  set Q := setS q (Cls b a')
  set y := yy q b
  have e5 : ((1 - y) * P) * ((1 - y) * Q) = y := by rw [e2, e3, e4]
  have e6 : ((1 - y) * (C (hp τ) + G)) = (1 - y) * C (hp τ) + y := by rw [mul_add, e1]
  have e7 : ((1 - y) * (C (hp (-τ)) + G)) = (1 - y) * C (hp (-τ)) + y := by rw [mul_add, e1]
  calc _ = ((1 - y) * (C (hp τ) + G)) * ((1 - y) * (C (hp (-τ)) + G)) - ((1 - y) * P) * ((1 - y) * Q) := by ring
    _ = _ := by rw [e5, e6, e7]; linear_combination (y * (1 - y)) * h2

theorem hp_mul (τ : ℝ) : hp τ * hp (-τ) = ((‖hp τ‖ ^ 2 : ℝ) : ℂ) := by
  have : hp (-τ) = (starRingEnd ℂ) (hp τ) := by
    simp only [hp, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
    push_cast; ring
  rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]

open Classical in
theorem ev_setS (r : ℕ → Prop) : ∃ x : ℝ, 0 ≤ x ∧ ev (setS q r) = x := by
  refine ⟨∑' s, if r s then (q : ℝ)⁻¹ ^ s else 0, tsum_nonneg fun s => by split_ifs <;> positivity, ?_⟩
  rw [ev, Complex.ofReal_tsum]
  refine tsum_congr fun s => ?_
  rw [setS, coeff_mk]; split_ifs <;> simp

theorem one_le_wt (hq : 2 ≤ q) : 3 / 2 ≤ wt q := by
  have : (2:ℝ) ≤ q := by exact_mod_cast hq
  unfold wt; linarith

open Classical in
/-- The shape of the short overlaps of two different words. -/
theorem shape (hq : 2 ≤ q) {l : ℕ} {A B : ℕ → Fin q} (hAB : ∃ i < l, A i ≠ B i) (τ : ℝ) :
    ∃ Hs J : PowerSeries ℂ, J * Hs = 1 ∧ W (wt q) J (49 / ‖hp τ‖ ^ 2) ∧
      W (wt q) (HS l A B τ - Hs) (26 * (4 * (3 / 4) ^ (l / 6 + 1)) * ‖hp τ‖) ∧ ‖hp τ‖ ^ 2 ≤ (ev Hs).re ∧
      ∃ c, W (wt q) Hs c := by
  set δ : ℝ := 4 * (3 / 4) ^ (l / 6 + 1) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hn := half_le_norm_hp τ
  set n := ‖hp τ‖ with hnd
  have hn0 : 0 < n := by linarith
  have hw := wt_nonneg (q := q)
  have hc1 : W (wt q) (C (hp τ)) n := W.C _
  have hc2 : W (wt q) (C (hp (-τ))) n := by rw [hnd, ← norm_hp_neg]; exact W.C _
  have h3 : ∀ u v : ℕ → Fin q, W (wt q) (ov l u v) 3 := fun u v => by
    rw [ov_eq]; exact setS_W (by simp)
  by_cases hboth : (∃ s, 0 < s ∧ s ≤ l / 6 ∧ Shift l B A s) ∧ ∃ t, 0 < t ∧ t ≤ l / 6 ∧ Shift l A B t
  · -- both cross overlaps: `H` is the constant `1 / 4 + τ ^ 2`
    obtain ⟨⟨s, hs0, hs, hsS⟩, t, ht0, ht, htS⟩ := hboth
    have hBA : ∃ i < l, B i ≠ A i := let ⟨i, a, b⟩ := hAB; ⟨i, a, fun h => b h.symm⟩
    have min_ex : ∀ u : ℕ → Fin q, Shift l u u (s + t) → ∃ p, MinPeriod l u p := by
      intro u h
      have h' : ∃ s, 0 < s ∧ Shift l u u s := ⟨s + t, by omega, h⟩
      exact ⟨Nat.find h', (Nat.find_spec h').1, (Nat.find_spec h').2, fun s a b => Nat.find_min' h' ⟨a, b⟩⟩
    obtain ⟨b, hb⟩ := min_ex B (shift_trans hsS htS)
    obtain ⟨p, hp⟩ := min_ex A (by rw [Nat.add_comm]; exact shift_trans htS hsS)
    obtain ⟨d1, f1, g1⟩ := both_overlap hsS htS hb (by omega) (by omega)
    obtain ⟨d2, f2, g2⟩ := both_overlap htS hsS hp (by omega) (by omega)
    obtain rfl : p = b := le_antisymm (hp.2.2 _ hb.1 f1) (hb.2.2 _ hp.1 f2)
    have hple := Nat.le_of_dvd (by omega) d1
    have nt := not_dvd_overlap hAB hp.2.1 hb.2.1 htS (by omega)
    have ns := not_dvd_overlap hBA hb.2.1 hp.2.1 hsS (by omega)
    have hself : ∀ u : ℕ → Fin q, MinPeriod l u p → W (wt q) (ov l u u - setS q (Cls p p)) δ := by
      intro u hu
      rw [ov_eq]
      refine setS_sub_W (l / 6) fun k hk => ?_
      have := short_periods (s := k) hu (by omega)
      constructor
      · rintro ⟨⟨a, _⟩, c⟩
        have c := this.1 c
        exact ⟨Nat.le_of_dvd a c, Nat.dvd_sub c dvd_rfl⟩
      · rintro ⟨a, c⟩
        refine ⟨⟨by have := hp.1; omega, by omega⟩, this.2 ?_⟩
        rw [← Nat.sub_add_cancel a]; exact Nat.dvd_add_self_right.2 c
    have hPW : W (wt q) (ov l B A - setS q (Cls p (p - t % p))) δ := by
      rw [ov_eq]
      refine setS_sub_W (l / 6) fun k hk => ?_
      rw [← dvd_iff_cls hp.1 nt]
      have := g1 k (by omega)
      exact ⟨fun h => ⟨h.1.1, this.1 h.2⟩, fun h => ⟨⟨h.1, by omega⟩, this.2 h.2⟩⟩
    have hQW : W (wt q) (ov l A B - setS q (Cls p (p - s % p))) δ := by
      rw [ov_eq]
      refine setS_sub_W (l / 6) fun k hk => ?_
      rw [← dvd_iff_cls hp.1 ns]
      have := g2 k (by omega)
      exact ⟨fun h => ⟨h.1.1, this.1 h.2⟩, fun h => ⟨⟨h.1, by omega⟩, this.2 h.2⟩⟩
    have m1 : t % p < p := Nat.mod_lt _ hp.1
    have m2 : s % p < p := Nat.mod_lt _ hp.1
    have m3 : 0 < t % p := Nat.pos_of_ne_zero fun h => nt (Nat.dvd_of_mod_eq_zero h)
    have m4 : 0 < s % p := Nat.pos_of_ne_zero fun h => ns (Nat.dvd_of_mod_eq_zero h)
    have m5 : (p - t % p) + (p - s % p) = p := by
      have h1 : p ∣ s % p + t % p := by
        rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd d1
      obtain ⟨j, hj⟩ := h1
      have : j = 1 := by
        rcases j with _ | _ | j
        · omega
        · rfl
        · nlinarith
      subst this; omega
    have hconst := both_const (q := q) τ hp.1 (show 0 < p - t % p by omega) (show 0 < p - s % p by omega) m5
    have hG3 : W (wt q) (setS q (Cls p p)) 3 := setS_W (by simp [Cls, hp.1.ne'])
    have hP3 : W (wt q) (setS q (Cls p (p - t % p))) 3 := setS_W (by simp [Cls]; omega)
    refine ⟨C (LittThreshold.hp τ * LittThreshold.hp (-τ)), C (LittThreshold.hp τ * LittThreshold.hp (-τ))⁻¹, ?_, ?_, ?_, ?_⟩
    · rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero (hp_ne _) (hp_ne _)), map_one]
    · refine (W.C _).mono ?_
      rw [norm_inv, norm_mul, norm_hp_neg, ← hnd, ← sq, ← one_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · rw [← hconst]
      have : HS l A B τ - ((C (LittThreshold.hp τ) + setS q (Cls p p)) * (C (LittThreshold.hp (-τ)) + setS q (Cls p p)) -
          setS q (Cls p (p - t % p)) * setS q (Cls p (p - s % p))) =
          (ov l A A - setS q (Cls p p)) * (C (LittThreshold.hp (-τ)) + ov l B B) +
          (C (LittThreshold.hp τ) + setS q (Cls p p)) * (ov l B B - setS q (Cls p p)) -
          ((ov l B A - setS q (Cls p (p - t % p))) * ov l A B +
            setS q (Cls p (p - t % p)) * (ov l A B - setS q (Cls p (p - s % p)))) := by
        rw [HS]; ring
      rw [this]
      refine ((((hself A hp).mul hw (hc2.add hw (h3 B B))).add hw ((hc1.add hw hG3).mul hw (hself B hb))).sub hw
        ((hPW.mul hw (h3 A B)).add hw (hP3.mul hw hQW))).mono ?_
      nlinarith [mul_nonneg hδ0 (sub_nonneg.2 hn)]
    · refine ⟨?_, _, W.C _⟩
      rw [ev_C, hp_mul, Complex.ofReal_re]
  · -- the short periods of a word
    have hper : ∀ u : ℕ → Fin q, ∃ p, W (wt q) (ov l u u - setS q fun s => 0 < s ∧ p ∣ s) δ := by
      intro u
      by_cases h : ∃ s, 0 < s ∧ s ≤ l / 6 ∧ Shift l u u s
      · have h' : ∃ s, 0 < s ∧ Shift l u u s := let ⟨s, a, _, b⟩ := h; ⟨s, a, b⟩
        have hmin : MinPeriod l u (Nat.find h') :=
          ⟨(Nat.find_spec h').1, (Nat.find_spec h').2, fun s a b => Nat.find_min' h' ⟨a, b⟩⟩
        have hle : Nat.find h' ≤ l / 6 := by
          obtain ⟨s, a, b, c⟩ := h
          exact (hmin.2.2 s a c).trans b
        refine ⟨Nat.find h', ?_⟩
        rw [ov_eq]
        refine setS_sub_W (l / 6) fun s hs => ?_
        have := short_periods (s := s) hmin (by omega)
        constructor
        · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, this.1 b⟩
        · rintro ⟨a, b⟩; exact ⟨⟨a, by omega⟩, this.2 b⟩
      · push Not at h
        refine ⟨0, ?_⟩
        rw [ov_eq]
        refine setS_sub_W (l / 6) fun s hs => ?_
        constructor
        · rintro ⟨⟨a, _⟩, b⟩; exact absurd b (h s a hs)
        · rintro ⟨a, b⟩; have := zero_dvd_iff.1 b; omega
    obtain ⟨p, hpW⟩ := hper A
    obtain ⟨b, hbW⟩ := hper B
    have g3 : ∀ p, W (wt q) (setS q fun s => 0 < s ∧ p ∣ s) 3 := fun p => setS_W (by simp)
    obtain ⟨J₁, e₁, w₁⟩ := period_inv (q := q) τ p
    obtain ⟨J₂, e₂, w₂⟩ := period_inv (q := q) (-τ) b
    rw [norm_hp_neg] at w₂
    have hPQ : W (wt q) (ov l B A * ov l A B) (3 * δ) := by
      rcases not_and_or.1 hboth with h | h
      · push Not at h
        rw [mul_comm 3 δ]
        refine W.mul hw ?_ (h3 A B)
        rw [ov_eq]; exact setS_zero_W _ fun s hs hr => h s hr.1.1 hs hr.2
      · push Not at h
        refine W.mul hw (h3 B A) ?_
        rw [ov_eq]; exact setS_zero_W _ fun s hs hr => h s hr.1.1 hs hr.2
    refine ⟨(C (hp τ) + setS q fun s => 0 < s ∧ p ∣ s) * (C (hp (-τ)) + setS q fun s => 0 < s ∧ b ∣ s), J₁ * J₂,
      ?_, ?_, ?_, ?_⟩
    · linear_combination (J₂ * (C (hp (-τ)) + setS q fun s => 0 < s ∧ b ∣ s)) * e₁ + e₂
    · refine (w₁.mul hw w₂).mono (le_of_eq ?_)
      rw [← hnd]; field_simp; norm_num
    · have : HS l A B τ - (C (hp τ) + setS q fun s => 0 < s ∧ p ∣ s) * (C (hp (-τ)) + setS q fun s => 0 < s ∧ b ∣ s) =
          (ov l A A - setS q fun s => 0 < s ∧ p ∣ s) * (C (hp (-τ)) + ov l B B) +
          (C (hp τ) + setS q fun s => 0 < s ∧ p ∣ s) * (ov l B B - setS q fun s => 0 < s ∧ b ∣ s) -
          ov l B A * ov l A B := by
        rw [HS]; ring
      rw [this]
      refine (((hpW.mul hw (hc2.add hw (h3 B B))).add hw ((hc1.add hw (g3 p)).mul hw hbW)).sub hw hPQ).mono ?_
      nlinarith [mul_nonneg hδ0 (sub_nonneg.2 hn)]
    · have w1 := hc1.add hw (g3 p)
      have w2 := hc2.add hw (g3 b)
      have hρ : 1 ≤ wt q := by linarith [one_le_wt hq]
      refine ⟨?_, _, w1.mul hw w2⟩
      obtain ⟨x, hx, ex⟩ := ev_setS (q := q) fun s => 0 < s ∧ p ∣ s
      obtain ⟨y, hy, ey⟩ := ev_setS (q := q) fun s => 0 < s ∧ b ∣ s
      rw [ev_mul hρ w1 w2, ev_add hρ hc1 (g3 p), ev_add hρ hc2 (g3 b), ev_C, ev_C, ex, ey]
      have e : (hp τ + x) * (hp (-τ) + y) = hp τ * hp (-τ) + (hp τ * y + hp (-τ) * x + x * y) := by ring
      rw [e, Complex.add_re, hp_mul, Complex.ofReal_re]
      have : 0 ≤ (hp τ * y + hp (-τ) * x + x * y).re := by
        simp only [hp, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        simp
        positivity
      linarith

/-- The series `H` has an inverse of size `1 / (1 / 4 + τ ^ 2)`, the same for all the pairs of long words, and at
`X = 1` its real part is at least half of `1 / 4 + τ ^ 2`. -/
theorem HS_inv (hq : 2 ≤ q) {l : ℕ} (hl : 5096 * (4 * (3 / 4 : ℝ) ^ (l / 6 + 1)) ≤ 1) {A B : ℕ → Fin q}
    (hAB : ∃ i < l, A i ≠ B i) (τ : ℝ) : ∃ J : PowerSeries ℂ, J * HS l A B τ = 1 ∧
      W (wt q) J (98 / ‖hp τ‖ ^ 2) ∧ ‖hp τ‖ ^ 2 / 2 ≤ (ev (HS l A B τ)).re := by
  obtain ⟨Hs, Js, h1, h2, h3, hre, cs, hcs⟩ := shape hq hAB τ
  have hn := half_le_norm_hp τ
  set n := ‖hp τ‖ with hnd
  have hn0 : 0 < n := by linarith
  have hw := wt_nonneg (q := q)
  have hρ : 1 ≤ wt q := by linarith [one_le_wt hq]
  have h4 : W (wt q) (Js * (HS l A B τ - Hs)) (1 / 2) := by
    refine (h2.mul hw h3).mono ?_
    have : 49 / n ^ 2 * (26 * (4 * (3 / 4 : ℝ) ^ (l / 6 + 1)) * n) = 1274 * (4 * (3 / 4 : ℝ) ^ (l / 6 + 1)) / n := by
      field_simp; norm_num
    rw [this, div_le_iff₀ hn0]
    linarith
  have h5 : coeff 0 (1 + Js * (HS l A B τ - Hs)) ≠ 0 := by
    intro h
    rw [map_add, coeff_zero_one] at h
    have h6 := h4.coeff_le hw 0
    rw [show coeff 0 (Js * (HS l A B τ - Hs)) = -1 by linear_combination h] at h6
    norm_num at h6
  obtain ⟨f, hf⟩ := exists_inv h5
  refine ⟨f * Js, ?_, ?_, ?_⟩
  · linear_combination hf + f * h1
  · refine ((h4.inv hw hf).mul hw h2).mono (le_of_eq ?_)
    ring
  · have e : HS l A B τ = Hs + (HS l A B τ - Hs) := by ring
    rw [e, ev_add hρ hcs h3, Complex.add_re]
    have h6 := (Complex.abs_re_le_norm _).trans (h3.norm_ev hρ)
    have h7 := (abs_le.1 h6).1
    have h8 : 26 * (4 * (3 / 4 : ℝ) ^ (l / 6 + 1)) * n ≤ n ^ 2 / 2 := by
      have : 26 * (4 * (3 / 4 : ℝ) ^ (l / 6 + 1)) ≤ 1 / 100 := by linarith
      nlinarith
    linarith

end LittThreshold
