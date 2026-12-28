import ZeilbergerUnfairBet.Exact.Win
import ZeilbergerUnfairBet.Exact.Far

/-!
# The exact place where one best class passes the next one
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l i j : ℕ} {A B A' B' : ℕ → Fin q} {c c' : Fin q}

omit [NeZero q] in
theorem c0_pow_tendsto (hq : 2 ≤ q) (k : ℕ) : Tendsto (fun l : ℕ => c0 q l * ((l:ℝ) + 4) ^ k) atTop (𝓝 0) := by
  obtain ⟨h0, h1⟩ := inv_bounds hq
  have h2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k (show |(q:ℝ)⁻¹| < 1 by rw [abs_of_pos h0]; linarith)).comp (tendsto_add_atTop_nat 4)
  have h3 := h2.mul_const (((q:ℝ)⁻¹ ^ 4)⁻¹)
  rw [zero_mul] at h3
  refine h3.congr fun l => ?_
  have : (q:ℝ)⁻¹ ^ 4 ≠ 0 := by positivity
  simp only [Function.comp, c0]
  rw [pow_add]; push_cast; field_simp

omit [NeZero q] in
/-- Any multiple of `q ^ (-l) (l + 4) ^ k` is small. -/
theorem c0_small (hq : 2 ≤ q) (k : ℕ) (K : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ l : ℕ in atTop, K * (c0 q l * ((l:ℝ) + 4) ^ k) ≤ η := by
  have := (c0_pow_tendsto hq k).const_mul K
  rw [mul_zero] at this
  exact this.eventually (ge_mem_nhds hη)

omit [NeZero q] in
theorem large2_ev (hq : 2 ≤ q) : ∀ᶠ l in atTop, Large2 q l := by
  filter_upwards [large_ev hq, c0_small hq 2 (10 ^ 16) one_pos] with l a b
  exact ⟨a, by linarith⟩

/-- `Σ s q ^ (-s)` over all `s`. -/
noncomputable def Di (q : ℕ) : ℝ := q * Gq q ^ 2

theorem Gl_exact (hq : 2 ≤ q) (hl : 0 < l) : Gl q l = Gq q - q * Gq q * c0 q l := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  have h0 : (q:ℝ) ≠ 0 := by have := NeZero.ne q; exact_mod_cast this
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q:ℝ) - 1 ≠ 0 := by linarith
  rw [Gl_eq hq, Gq, c0, pow_succ]
  field_simp

theorem Dl_exact (hq : 2 ≤ q) (l : ℕ) : Dl q l = Di q - c0 q l * (1 + Gq q) * (l + Gq q) := by
  have h0 : (q:ℝ) ≠ 0 := by have := NeZero.ne q; exact_mod_cast this
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q:ℝ) - 1 ≠ 0 := by linarith
  have hG : 1 + Gq q = q * Gq q := by rw [Gq]; field_simp; ring
  induction l with
  | zero => rw [Di, c0, pow_zero, hG]; simp [Dl]; ring
  | succ l ih =>
    have e : Dl q (l + 1) = Dl q l + l * ((q:ℝ)⁻¹) ^ l := by rw [Dl, Finset.sum_range_succ]; rfl
    rw [e, ih, hG, c0, c0, pow_succ, Gq]; push_cast
    field_simp
    ring

theorem Gq_le' (hq : 2 ≤ q) : 0 < Gq q ∧ Gq q ≤ 1 ∧ q * Gq q ≤ 2 := by
  refine ⟨Gq_pos hq, Gq_le hq, ?_⟩
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have : q * Gq q = 1 + Gq q := by rw [Gq]; have : (q:ℝ) - 1 ≠ 0 := by linarith
                                   field_simp; ring
  linarith [Gq_le hq]

theorem Di_bd (hq : 2 ≤ q) : 0 ≤ Di q ∧ Di q ≤ 2 := by
  obtain ⟨a, b, c⟩ := Gq_le' hq
  refine ⟨by unfold Di; positivity, ?_⟩
  rw [Di, pow_two, ← mul_assoc]; nlinarith

theorem Dl_bd (hq : 2 ≤ q) (l : ℕ) : 0 ≤ Dl q l ∧ Dl q l ≤ 2 := by
  obtain ⟨a, b, -⟩ := Gq_le' hq
  refine ⟨Finset.sum_nonneg fun s _ => by positivity, ?_⟩
  have h1 := Dl_exact hq l
  have h2 := (Di_bd hq).2
  have h3 := c0_pos (q := q) (l := l)
  have : 0 ≤ c0 q l * (1 + Gq q) * (l + Gq q) := by positivity
  linarith

theorem En_bd (hq : 2 ≤ q) (i : ℕ) : 1 ≤ En q i ∧ En q i ≤ 2 := ⟨En_one_le hq i, by linarith [En_lt_top hq i, Gq_le hq]⟩

theorem Jq_L0 (hq : 2 ≤ q) {y : ℝ} (hy : 0 < y) : (Jq q y : ℂ) = L0 (Gq q) y := gap_L0 (Gq_pos hq).le (Gq_le hq) hy

/-- The second term of the class `i` at the length `l = m`. -/
noncomputable def Wq (q i : ℕ) (m x : ℝ) : ℝ :=
  (V (En q i) (sg1 q i) (Di q) m (Gq q) (x * En q i) - q * Gq q * (x * En q i) * R1 (Gq q) (x * En q i)).re

theorem Wq_eq (i : ℕ) (m x : ℝ) : Wq q i m x =
    (V (En q i) (sg1 q i) (Di q) m (Gq q) (x * En q i) - q * Gq q * ((x * En q i : ℝ) : ℂ) * R1 (Gq q) (x * En q i)).re := by
  rw [Wq]; push_cast; rfl

/-- The coefficient of the length in the second term. -/
noncomputable def Pq (q i : ℕ) (x : ℝ) : ℝ := (En q i * (L1 (Gq q) (x * En q i) - (x * En q i : ℝ) * L2 (Gq q) (x * En q i))).re

theorem Wq_affine (i : ℕ) (m x : ℝ) : Wq q i m x = m * Pq q i x + Wq q i 0 x := by
  rw [Wq, Pq, Wq, ← Complex.re_ofReal_mul, ← Complex.add_re]
  congr 1
  rw [V, V]; push_cast; ring

theorem Wq_lip (hq : 2 ≤ q) (i : ℕ) {m x x' M : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hx' : 0 ≤ x') (hM : 1 ≤ M) (hxM : x' ≤ M) :
    |Wq q i m x' - Wq q i m x| ≤ 10 ^ 7 * M ^ 2 * (m + 1) * |x' - x| := by
  obtain ⟨e1, e2⟩ := En_bd hq i
  obtain ⟨g0, g1, g2⟩ := Gq_le' hq
  obtain ⟨d0, d1⟩ := Di_bd hq
  obtain ⟨s0, s1⟩ : 0 ≤ sg1 q i ∧ sg1 q i ≤ 2 := Dl_bd hq (i + 1)
  have hE : 0 ≤ En q i := by linarith
  have hy : 0 ≤ x * En q i := by positivity
  have hy' : 0 ≤ x' * En q i := by positivity
  have hyM : x' * En q i ≤ 2 * M := by nlinarith
  have hyy : |x' * En q i - x * En q i| ≤ 2 * |x' - x| := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hE]; nlinarith [abs_nonneg (x' - x)]
  have h1 := V_lip hE e2 s0 s1 d0 d1 d0 d1 hm g0.le g0.le hy hy' (show 1 ≤ 2 * M by linarith) hyM
  obtain ⟨-, -, h2, -⟩ := joint4 g0.le g0.le hy hy' (show 1 ≤ 2 * M by linarith) hyM
  obtain ⟨-, -, h3, -⟩ := bd4 g0.le hy
  rw [sub_self, abs_zero, sub_self, abs_zero, zero_add, add_zero] at h1
  rw [sub_self, abs_zero, zero_add] at h2
  set y := x * En q i with hyd
  set y' := x' * En q i with hyd'
  set t := |y' - y|
  have ht : 0 ≤ t := abs_nonneg _
  have n1 : ‖((q * Gq q : ℝ) : ℂ)‖ ≤ 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact g2
  have n2 : ‖(y' : ℂ)‖ ≤ 2 * M := by rw [Complex.norm_real, Real.norm_of_nonneg hy']; exact hyM
  have n3 : ‖((y' - y : ℝ) : ℂ)‖ ≤ t := by rw [Complex.norm_real]; rfl
  have e : ((V (En q i) (sg1 q i) (Di q) m (Gq q) y' - q * Gq q * y' * R1 (Gq q) y') - (V (En q i) (sg1 q i) (Di q) m (Gq q) y - q * Gq q * y * R1 (Gq q) y) : ℂ) =
      (V (En q i) (sg1 q i) (Di q) m (Gq q) y' - V (En q i) (sg1 q i) (Di q) m (Gq q) y) - ((q * Gq q : ℝ) : ℂ) * (y' * (R1 (Gq q) y' - R1 (Gq q) y) + ((y' - y : ℝ) : ℂ) * R1 (Gq q) y) := by
    push_cast; ring
  have h4 := norm_sub_bd h1 (norm_mul_bd n1 (norm_add_bd (norm_mul_bd n2 h2) (norm_mul_bd n3 h3)))
  rw [← e] at h4
  have h5 := (Complex.abs_re_le_norm _).trans h4
  have e3 : Wq q i m x' - Wq q i m x = ((V (En q i) (sg1 q i) (Di q) m (Gq q) y' - q * Gq q * y' * R1 (Gq q) y') - (V (En q i) (sg1 q i) (Di q) m (Gq q) y - q * Gq q * y * R1 (Gq q) y) : ℂ).re := by
    rw [Wq_eq, Wq_eq, ← Complex.sub_re]
  rw [e3]
  refine h5.trans ?_
  have m2 : 1 ≤ M ^ 2 * (m + 1) := one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
  have m3 : M ^ 2 ≤ M ^ 2 * (m + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  have q1 : 10 ^ 5 * (2 * M) ^ 2 * (m + 1) * t + 2 * (2 * M * (1000 * (2 * M) * t) + t * 32) = (4 * 10 ^ 5 * (M ^ 2 * (m + 1)) + 8000 * M ^ 2 + 64) * t := by ring
  rw [q1]
  have q2 : 4 * 10 ^ 5 * (M ^ 2 * (m + 1)) + 8000 * M ^ 2 + 64 ≤ 5 * 10 ^ 5 * (M ^ 2 * (m + 1)) := by linarith
  calc _ ≤ 5 * 10 ^ 5 * (M ^ 2 * (m + 1)) * (2 * |x' - x|) := mul_le_mul q2 hyy ht (by positivity)
    _ ≤ _ := by have : 0 ≤ M ^ 2 * (m + 1) * |x' - x| := by positivity
                linarith

/-- The expansion of the difference of the probabilities for a best class. -/
theorem win_expand (hq : 2 ≤ q) (i : ℕ) {α Y : ℝ} (hα : 0 < α) (hY : 1 ≤ Y) : ∃ K, 0 < K ∧ ∀ᶠ l in atTop, ∀ A B : ℕ → Fin q, ∀ c,
    (∀ i < l, B i = c) → Wn l i A c → ∀ N : ℕ, α ≤ N * c0 q l → N * c0 q l ≤ Y →
      |(dlt l A B N).re - Jq q (En q i * (N * c0 q l)) - c0 q l * Wq q i l (N * c0 q l)| ≤ K * (c0 q l ^ 2 * (l + 4) ^ 4) := by
  obtain ⟨D, hD, hmain⟩ := delta_second hq hY
  obtain ⟨e1, e2⟩ := En_bd hq i
  obtain ⟨g0, g1, g2⟩ := Gq_le' hq
  obtain ⟨d0, d1⟩ := Di_bd hq
  obtain ⟨s0, s1⟩ : 0 ≤ sg1 q i ∧ sg1 q i ≤ 2 := Dl_bd hq (i + 1)
  have hE : 0 ≤ En q i := by linarith
  refine ⟨D * (1 / α + 1) + 10 ^ 5 * (2 * Y) ^ 2 * 6 + (64 * (2 * Y) ^ 2 + 16 * (2 * Y)) * 4, by positivity, ?_⟩
  filter_upwards [large2_ev hq, c0_small hq 1 (Y * 10 ^ 11) one_pos, eventually_gt_atTop (2 * i)] with l h1 h2 h3 A B c hB hA N hN hNY
  have hc := c0_pos (q := q) (l := l)
  have hl : 0 < l := by omega
  obtain ⟨w1, w2, w3, -, -⟩ := hA.kk hq hB h3
  have hh1 := Gl_lt_one hq l
  have hh0 : 0 ≤ Gl q l := by have := vv_nonneg l B B; rwa [(hA.values hq hB h3).1] at this
  have hx0 : 0 < N * c0 q l := hα.trans_le hN
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hx0
    · exact h
  have hNR : (0:ℝ) < N := by exact_mod_cast hN0
  have m1 := hmain l h1 (by rw [pow_one] at h2; linarith) A B ⟨l - 1, by omega, by rw [hB _ (by omega)]; exact hA.2⟩ (by rw [w3]; linarith) (by rw [w1]; exact hh0) N hN0 hNY
  rw [hA.S2 hq hB h3 hx0.le, w1, w2, w3, Real.sqrt_sq (by linarith)] at m1
  set x := N * c0 q l with hx
  set y := x * En q i with hy
  have hy0 : 0 < y := by positivity
  have hyM : y ≤ 2 * Y := by nlinarith
  rw [gap_L0 hh0 hh1.le hy0] at m1
  have m2 := L0_h (h := Gq q) (h' := Gl q l) g0.le hh0 hy0.le
  obtain ⟨t0, t1⟩ := Dl_bd hq l
  have m3 := V_lip (m := l) hE e2 s0 s1 d0 d1 t0 t1 (Nat.cast_nonneg l) g0.le hh0 hy0.le hy0.le (show 1 ≤ 2 * Y by linarith) hyM
  rw [sub_self, abs_zero, add_zero] at m3
  have eG : Gl q l - Gq q = -(q * Gq q * c0 q l) := by rw [Gl_exact hq hl]; ring
  have eD : Dl q l - Di q = -(c0 q l * (1 + Gq q) * (l + Gq q)) := by rw [Dl_exact hq l]; ring
  have aG : |Gl q l - Gq q| ≤ 2 * c0 q l := by
    rw [eG, abs_neg, abs_of_nonneg (by positivity)]; gcongr
  have aD : |Dl q l - Di q| ≤ 2 * c0 q l * (l + 1) := by
    rw [eD, abs_neg, abs_of_nonneg (by positivity)]
    calc _ ≤ c0 q l * 2 * (l + 1) := by gcongr; linarith
      _ = _ := by ring
  rw [show ((Gl q l : ℂ) - (Gq q : ℂ)) = ((-(q * Gq q * c0 q l) : ℝ) : ℂ) by rw [← eG]; push_cast; ring] at m2
  set ε := c0 q l
  set S := V (En q i) (sg1 q i) (Dl q l) l (Gl q l) y
  set S0 := V (En q i) (sg1 q i) (Di q) l (Gq q) y
  have key : ‖dlt l A B N - Jq q y - ε * (S0 - q * Gq q * y * R1 (Gq q) y)‖ ≤
      D * (ε * (l + 4) ^ 3 / N + ε ^ 2 * (l + 4) ^ 4) + ((64 * y ^ 2 + 16 * y) * (2 * ε) ^ 2 + ε * (10 ^ 5 * (2 * Y) ^ 2 * (l + 1) * (2 * ε + 2 * ε * (l + 1)))) := by
    rw [Jq_L0 hq hy0]
    have e : dlt l A B N - L0 (Gq q) y - ε * (S0 - q * Gq q * y * R1 (Gq q) y) = (dlt l A B N - L0 (Gl q l) y - ε * S) +
        ((L0 (Gl q l) y - L0 (Gq q) y - ((-(q * Gq q * ε) : ℝ) : ℂ) * (y * R1 (Gq q) y)) + ε * (S - S0)) := by push_cast; ring
    rw [e]
    refine norm_add_bd m1 (norm_add_bd (m2.trans ?_) (norm_mul_bd (by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]) (m3.trans ?_)))
    · rw [← sq_abs (Gl q l - Gq q)]; gcongr
    · gcongr
  have k2 := (Complex.abs_re_le_norm _).trans key
  have e : (dlt l A B N - Jq q y - ε * (S0 - q * Gq q * y * R1 (Gq q) y)).re = (dlt l A B N).re - Jq q (En q i * x) - ε * Wq q i l x := by
    rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Wq_eq, mul_comm (En q i) x]
  rw [e] at k2
  refine k2.trans ?_
  set L : ℝ := (l:ℝ) + 4 with hL
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hL1 : 1 ≤ L := by linarith
  have z1 : ε * L ^ 3 / N ≤ 1 / α * (ε ^ 2 * L ^ 4) := by
    rw [div_le_iff₀ hNR]
    have : 1 ≤ 1 / α * x := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hα]; linarith
    calc ε * L ^ 3 = 1 * (ε * L ^ 3) := by ring
      _ ≤ (1 / α * x) * (ε * L ^ 4) := by
          refine mul_le_mul this ?_ (by positivity) (by positivity)
          gcongr <;> norm_num
      _ = _ := by rw [hx]; ring
  have z2 : ε ^ 2 ≤ ε ^ 2 * L ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1)
  have z3 : ((l:ℝ) + 1) * (2 * ε + 2 * ε * (l + 1)) * ε ≤ 4 * (ε ^ 2 * L ^ 4) := by
    have a1 : (l:ℝ) + 1 ≤ L := by linarith
    have a2 : 2 * ε + 2 * ε * ((l:ℝ) + 1) ≤ 4 * ε * L := by nlinarith
    calc _ ≤ L * (4 * ε * L) * ε := by gcongr
      _ = 4 * (ε ^ 2 * L ^ 2) := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have z4 : (64 * y ^ 2 + 16 * y) * (2 * ε) ^ 2 ≤ (64 * (2 * Y) ^ 2 + 16 * (2 * Y)) * 4 * (ε ^ 2 * L ^ 4) := by
    calc _ = (64 * y ^ 2 + 16 * y) * 4 * ε ^ 2 := by ring
      _ ≤ _ := by gcongr
  have z5 : ε * (10 ^ 5 * (2 * Y) ^ 2 * (l + 1) * (2 * ε + 2 * ε * (l + 1))) ≤ 10 ^ 5 * (2 * Y) ^ 2 * (4 * (ε ^ 2 * L ^ 4)) := by
    calc _ = 10 ^ 5 * (2 * Y) ^ 2 * (((l:ℝ) + 1) * (2 * ε + 2 * ε * (l + 1)) * ε) := by ring
      _ ≤ _ := by gcongr
  have z6 : D * (ε * L ^ 3 / N + ε ^ 2 * L ^ 4) ≤ D * (1 / α * (ε ^ 2 * L ^ 4) + ε ^ 2 * L ^ 4) := by gcongr
  have z7 : 0 ≤ 10 ^ 5 * (2 * Y) ^ 2 * (ε ^ 2 * L ^ 4) := by positivity
  linarith

/-! ### The crossing -/

/-- The slope of the difference of the two limit functions at their crossing. -/
noncomputable def slope (hq : 2 ≤ q) (j : ℕ) : ℝ :=
  En q j * deriv (Jq q) (En q j * xq hq j) - En q (j + 1) * deriv (Jq q) (En q (j + 1) * xq hq j)

/-- The coefficient of the length. -/
noncomputable def aq (hq : 2 ≤ q) (j : ℕ) : ℝ := -(Pq q j (xq hq j) - Pq q (j + 1) (xq hq j)) / slope hq j

/-- The constant term. -/
noncomputable def bq (hq : 2 ≤ q) (j : ℕ) : ℝ := -(Wq q j 0 (xq hq j) - Wq q (j + 1) 0 (xq hq j)) / slope hq j

/-- The exact place of the crossing: `x q ^ l + a l + b`. -/
noncomputable def tq (hq : 2 ≤ q) (j l : ℕ) : ℝ := xq hq j * q ^ l + aq hq j * l + bq hq j

theorem Jq_quad (hq : 2 ≤ q) {y : ℝ} (hy : 0 < y) : ∀ y', 0 < y' → |Jq q y' - Jq q y - (y' - y) * deriv (Jq q) y| ≤ 16 * (y' - y) ^ 2 := by
  have h1 : ∀ y', 0 < y' → |Jq q y' - Jq q y - (y' - y) * -(L1 (Gq q) y).re| ≤ 16 * (y' - y) ^ 2 := by
    intro y' hy'
    have := L0_second (Gq_pos hq).le hy.le hy'.le
    rw [← Jq_L0 hq hy, ← Jq_L0 hq hy'] at this
    have h2 := (Complex.abs_re_le_norm _).trans this
    rw [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, ← Complex.ofReal_sub, Complex.re_ofReal_mul] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 1; ring
  have h2 : HasDerivAt (Jq q) (-(L1 (Gq q) y).re) y := by
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun y' => (y' - y) ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 16 ?_
      filter_upwards [lt_mem_nhds hy] with y' hy'
      rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact h1 y' hy'
    · have : (fun y' : ℝ => (y' - y) ^ 2) = fun y' => (y' - y) * (y' - y) := by funext; ring
      rw [this]
      have h3 : (fun y' : ℝ => y' - y) =o[𝓝 y] fun _ => (1:ℝ) := by
        rw [Asymptotics.isLittleO_one_iff]
        have : Tendsto (fun y' : ℝ => y' - y) (𝓝 y) (𝓝 (y - y)) := tendsto_id.sub_const y
        rwa [sub_self] at this
      simpa using h3.mul_isBigO (Asymptotics.isBigO_refl (fun y' : ℝ => y' - y) (𝓝 y))
  rw [h2.deriv]; exact h1

end LittExact
