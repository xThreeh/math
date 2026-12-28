import ZeilbergerUnfairBet.Exact.Cross

/-!
# The crossing of two consecutive best classes
-/

open Set Filter Topology

namespace LittExact

open LittThreshold

theorem pos_min {F : ℝ → ℝ} {a b : ℝ} (hF : ContinuousOn F (Icc a b)) (h : ∀ x ∈ Icc a b, 0 < F x) : ∃ m, 0 < m ∧ ∀ x ∈ Icc a b, m ≤ F x := by
  rcases (Icc a b).eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun x hx => by rw [h0] at hx; exact absurd hx (notMem_empty x)⟩
  · obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn h0 hF
    exact ⟨F z, h z hz, fun x hx => hmin hx⟩

/-- The estimate near the crossing. -/
theorem near_cross {D κ ε v s u e1 e2 e3 S0 L KL K η δ : ℝ} (hD : 0 < D) (hε : 0 < ε) (hL : 1 ≤ L) (hKL : 0 ≤ KL) (hK : 0 ≤ K) (hS : 0 ≤ S0)
    (hu : u = ε * (v + s)) (hs : |s| ≤ S0 * L) (huκ : |u| ≤ κ) (h1 : |e1| ≤ K * (ε ^ 2 * L ^ 4)) (h2 : |e2| ≤ KL * L * |u|) (h3 : |e3| ≤ 128 * u ^ 2)
    (hδ : δ = D * u + e3 + ε * (-(D * s) + e2) + e1) (k1 : 128 * κ ≤ D / 8) (k2 : (128 * S0 + KL) * (ε * L ^ 1) ≤ D / 8)
    (k3 : (128 * S0 ^ 2 + KL * S0 + K) * (ε * L ^ 4) ≤ D * η / 4) (hη : 0 < η) : |δ - ε * D * v| ≤ ε * D * |v| / 4 + ε * D * η / 4 := by
  have e : δ - ε * D * v = e3 + ε * e2 + e1 := by rw [hδ, hu]; ring
  have av := abs_nonneg v
  have as := abs_nonneg s
  have au : |u| ≤ ε * |v| + ε * (S0 * L) := by
    rw [hu, abs_mul, abs_of_pos hε, ← mul_add]; exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) hε.le
  have au0 := abs_nonneg u
  have q3 : |e3| ≤ 128 * κ * (ε * |v|) + 128 * (ε * |v| + ε * (S0 * L)) * (ε * (S0 * L)) := by
    refine h3.trans ?_
    rw [← sq_abs]
    calc 128 * |u| ^ 2 = 128 * |u| * |u| := by ring
      _ ≤ 128 * |u| * (ε * |v| + ε * (S0 * L)) := by gcongr
      _ = 128 * |u| * (ε * |v|) + 128 * |u| * (ε * (S0 * L)) := by ring
      _ ≤ _ := by gcongr
  have q2 : |ε * e2| ≤ ε * (KL * L * (ε * |v| + ε * (S0 * L))) := by
    rw [abs_mul, abs_of_pos hε]; gcongr; exact h2.trans (by gcongr)
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have p1 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have a1 : 128 * κ * (ε * |v|) ≤ D / 8 * (ε * |v|) := by gcongr
  have a2 : (128 * S0 + KL) * (ε * L ^ 1) * (ε * |v|) ≤ D / 8 * (ε * |v|) := by gcongr
  have a3 : (128 * S0 ^ 2 + KL * S0) * (ε * L ^ 2) * ε + K * (ε * L ^ 4) * ε ≤ D * η / 4 * ε := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right k3 hε.le)
    have : (128 * S0 ^ 2 + KL * S0) * (ε * L ^ 2) * ε ≤ (128 * S0 ^ 2 + KL * S0) * (ε * L ^ 4) * ε := by gcongr
    linarith
  have b : 128 * κ * (ε * |v|) + 128 * (ε * |v| + ε * (S0 * L)) * (ε * (S0 * L)) + ε * (KL * L * (ε * |v| + ε * (S0 * L))) + K * (ε ^ 2 * L ^ 4) =
      128 * κ * (ε * |v|) + (128 * S0 + KL) * (ε * L ^ 1) * (ε * |v|) + ((128 * S0 ^ 2 + KL * S0) * (ε * L ^ 2) * ε + K * (ε * L ^ 4) * ε) := by ring
  linarith

variable {q : ℕ} [NeZero q]

theorem slope_pos (hq : 2 ≤ q) (j : ℕ) : 0 < slope hq j := deriv_pos hq (xq_spec hq j)

theorem q_c0 (l : ℕ) : (q:ℝ) ^ l * c0 q l = 1 := by
  have h0 : (q:ℝ) ≠ 0 := by have := NeZero.ne q; exact_mod_cast this
  rw [c0, ← mul_pow, mul_inv_cancel₀ h0, one_pow]

set_option maxHeartbeats 1600000 in
/-- One best class passes the next one exactly at `tq`. -/
theorem cross (hq : 2 ≤ q) (j : ℕ) {α Y η : ℝ} (hα : 0 < α) (hY : 1 ≤ Y) (hη : 0 < η) : ∀ᶠ l in atTop, ∀ A B A' B' : ℕ → Fin q, ∀ c c',
    (∀ i < l, B i = c) → Wn l j A c → (∀ i < l, B' i = c') → Wn l (j + 1) A' c' → ∀ N : ℕ, α ≤ N * c0 q l → N * c0 q l ≤ Y →
      (tq hq j l + η ≤ N → (dlt l A' B' N).re < (dlt l A B N).re) ∧ (N ≤ tq hq j l - η → (dlt l A B N).re < (dlt l A' B' N).re) := by
  obtain ⟨K1, hK1, w1⟩ := win_expand hq j hα hY
  obtain ⟨K2, hK2, w2⟩ := win_expand hq (j + 1) hα hY
  set x0 := xq hq j with hx0d
  have hx0 : 0 < x0 := (xq_spec hq j).1
  set D := slope hq j with hDd
  have hD : 0 < D := slope_pos hq j
  obtain ⟨e1, e2⟩ := En_bd hq j
  obtain ⟨f1, f2⟩ := En_bd hq (j + 1)
  set E := En q j with hE
  set E' := En q (j + 1) with hE'
  set F : ℝ → ℝ := fun x => Jq q (E * x) - Jq q (E' * x) with hF
  set M := max Y x0 with hMd
  have hM1 : 1 ≤ M := hY.trans (le_max_left _ _)
  set KL := 2 * (10 ^ 7 * M ^ 2) with hKLd
  set S0 := |aq hq j| + |bq hq j| with hS0
  have hS00 : 0 ≤ S0 := by positivity
  set κ := D / 1024 with hκd
  have hκ : 0 < κ := by positivity
  have hcont : ContinuousOn F (Ici 0) := by
    have h1 := (Jq_shape hq).1
    refine ContinuousOn.sub (h1.comp (by fun_prop) fun x hx => ?_) (h1.comp (by fun_prop) fun x hx => ?_)
    · exact mul_nonneg (show 0 ≤ E by linarith) hx
    · exact mul_nonneg (show 0 ≤ E' by linarith) hx
  obtain ⟨m1, hm1, hF1⟩ := pos_min (F := F) (a := x0 + κ) (b := Y) (hcont.mono fun x hx => by simp only [mem_Ici]; linarith [hx.1])
    fun x hx => sub_pos.2 ((xq_spec hq j).after hq (show x0 < x by linarith [hx.1]) le_rfl)
  obtain ⟨m2, hm2, hF2⟩ := pos_min (F := fun x => -F x) (a := α) (b := x0 - κ) (hcont.mono fun x hx => by simp only [mem_Ici]; linarith [hx.1]).neg
    fun x hx => by
      have hx1 : 0 < x := lt_of_lt_of_le hα hx.1
      have := (xq_spec hq j).before hq hx1 (show x < x0 by linarith [hx.2]) (z := E * x) (by positivity) le_rfl
      simp only [hF]; linarith
  set m := min m1 m2
  have hm : 0 < m := lt_min hm1 hm2
  filter_upwards [w1, w2, c0_small hq 1 (128 * S0 + KL) (show 0 < D / 8 by positivity),
    c0_small hq 4 (128 * S0 ^ 2 + KL * S0 + (K1 + K2)) (show 0 < D * η / 4 by positivity), c0_small hq 1 S0 (show 0 < κ / 2 by positivity),
    c0_small hq 4 (D * S0 + KL * (2 * M) + (K1 + K2)) (show 0 < m / 2 by positivity)] with l a1 a2 k2 k3 k4 k5
  intro A B A' B' c c' hB hA hB' hA' N hN hNY
  have r1 := a1 A B c hB hA N hN hNY
  have r2 := a2 A' B' c' hB' hA' N hN hNY
  have hε := c0_pos (q := q) (l := l)
  set ε := c0 q l
  set x := N * ε with hx
  set L : ℝ := (l:ℝ) + 4 with hL
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hL1 : 1 ≤ L := by linarith
  set s := aq hq j * l + bq hq j with hs
  set v := (N:ℝ) - tq hq j l with hv
  have hx0' : 0 < x := hα.trans_le hN
  have hu : x - x0 = ε * (v + s) := by
    have : ε * (v + s) = N * ε - x0 * (q ^ l * ε) := by rw [hv, hs, tq]; ring
    rw [this, q_c0, mul_one]
  have hsS : |s| ≤ S0 * L := by
    have h1 : |aq hq j * l| ≤ |aq hq j| * L := by rw [abs_mul, abs_of_nonneg hl0]; gcongr; linarith
    have h2 : |bq hq j| ≤ |bq hq j| * L := le_mul_of_one_le_right (abs_nonneg _) hL1
    refine (abs_add_le _ _).trans ?_
    rw [hS0, add_mul]; linarith
  have hDs : D * s = -(Wq q j l x0 - Wq q (j + 1) l x0) := by
    have h1 : D * aq hq j = -(Pq q j x0 - Pq q (j + 1) x0) := by rw [aq, ← hDd, ← hx0d]; field_simp
    have h2 : D * bq hq j = -(Wq q j 0 x0 - Wq q (j + 1) 0 x0) := by rw [bq, ← hDd, ← hx0d]; field_simp
    rw [Wq_affine j, Wq_affine (j + 1), hs]
    linear_combination (l:ℝ) * h1 + h2
  have hxM : x ≤ M := hNY.trans (le_max_left _ _)
  have l1 := Wq_lip hq j hl0 hx0.le hx0'.le hM1 hxM
  have l2 := Wq_lip hq (j + 1) hl0 hx0.le hx0'.le hM1 hxM
  set w := (Wq q j l x - Wq q (j + 1) l x) - (Wq q j l x0 - Wq q (j + 1) l x0) with hw
  have hwb : |w| ≤ KL * L * |x - x0| := by
    have : w = (Wq q j l x - Wq q j l x0) - (Wq q (j + 1) l x - Wq q (j + 1) l x0) := by rw [hw]; ring
    rw [this]
    refine (abs_sub _ _).trans ((add_le_add l1 l2).trans ?_)
    have : 10 ^ 7 * M ^ 2 * ((l:ℝ) + 1) * |x - x0| ≤ 10 ^ 7 * M ^ 2 * L * |x - x0| := by gcongr; linarith
    rw [hKLd]; linarith
  set r := ((dlt l A B N).re - Jq q (E * x) - ε * Wq q j l x) - ((dlt l A' B' N).re - Jq q (E' * x) - ε * Wq q (j + 1) l x) with hr
  have hrb : |r| ≤ (K1 + K2) * (ε ^ 2 * L ^ 4) := (abs_sub _ _).trans ((add_le_add r1 r2).trans (le_of_eq (by ring)))
  set δ := (dlt l A B N).re - (dlt l A' B' N).re with hδ
  have hδ1 : δ = F x + ε * (-(D * s) + w) + r := by rw [hDs, hw, hr]; simp only [hF]; ring
  suffices h : (η ≤ v → 0 < δ) ∧ (v ≤ -η → δ < 0) from
    ⟨fun h1 => by have := h.1 (by linarith); linarith, fun h1 => by have := h.2 (by linarith); linarith⟩
  by_cases hnear : |x - x0| ≤ κ
  · have q1 := Jq_quad hq (show 0 < E * x0 by positivity) (E * x) (by positivity)
    have q2 := Jq_quad hq (show 0 < E' * x0 by positivity) (E' * x) (by positivity)
    set e3 := (Jq q (E * x) - Jq q (E * x0) - (E * x - E * x0) * deriv (Jq q) (E * x0)) -
      (Jq q (E' * x) - Jq q (E' * x0) - (E' * x - E' * x0) * deriv (Jq q) (E' * x0)) with he3
    have h3 : |e3| ≤ 128 * (x - x0) ^ 2 := by
      refine (abs_sub _ _).trans ((add_le_add q1 q2).trans ?_)
      have b1 : E ^ 2 ≤ 2 ^ 2 := by gcongr
      have b2 : E' ^ 2 ≤ 2 ^ 2 := by gcongr
      have : 16 * (E * x - E * x0) ^ 2 + 16 * (E' * x - E' * x0) ^ 2 = 16 * (E ^ 2 + E' ^ 2) * (x - x0) ^ 2 := by ring
      rw [this]; gcongr; linarith
    have hF3 : F x = D * (x - x0) + e3 := by
      have := (xq_spec hq j).2
      simp only [hF]; rw [he3, hDd, slope]; linarith
    have key := near_cross (v := v) (δ := δ) hD hε hL1 (by positivity) (by positivity) hS00 hu hsS hnear hrb hwb h3 (by rw [hδ1, hF3])
      (by rw [hκd]; linarith) k2 k3 hη
    obtain ⟨b1, b2⟩ := abs_le.1 key
    have hp : 0 < ε * D := by positivity
    constructor
    · intro hv1
      rw [abs_of_pos (hη.trans_le hv1)] at b1
      have := mul_le_mul_of_nonneg_left hv1 hp.le
      have := mul_pos hp hη
      linarith
    · intro hv1
      rw [abs_of_neg (by linarith)] at b2
      have := mul_le_mul_of_nonneg_left hv1 hp.le
      have := mul_pos hp hη
      linarith
  · have hu2 : |x - x0| ≤ 2 * M := by
      have : x0 ≤ M := le_max_right _ _
      rw [abs_le]; constructor <;> linarith
    have t1 : |ε * (-(D * s) + w) + r| ≤ m / 2 := by
      have b1 : |-(D * s) + w| ≤ D * (S0 * L) + KL * L * (2 * M) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ (hwb.trans (by gcongr)))
        rw [abs_neg, abs_mul, abs_of_pos hD]; gcongr
      have b2 : |ε * (-(D * s) + w)| ≤ ε * (D * (S0 * L) + KL * L * (2 * M)) := by rw [abs_mul, abs_of_pos hε]; gcongr
      refine (abs_add_le _ _).trans ((add_le_add b2 hrb).trans (le_trans ?_ k5))
      have c1 : L ≤ L ^ 4 := le_self_pow₀ hL1 (by norm_num)
      have hε1 : ε ≤ 1 := by
        obtain ⟨y0, y1⟩ := inv_bounds hq
        exact pow_le_one₀ y0.le (by linarith)
      have c2 : ε ^ 2 * L ^ 4 ≤ ε * L ^ 4 := by gcongr; nlinarith
      have c3 : ε * (D * (S0 * L) + KL * L * (2 * M)) = (D * S0 + KL * (2 * M)) * (ε * L) := by ring
      rw [c3, add_mul _ (K1 + K2)]
      gcongr
    obtain ⟨t2, t3⟩ := abs_le.1 t1
    have t4 : |ε * s| ≤ κ / 2 := by
      rw [abs_mul, abs_of_pos hε]
      refine le_trans ?_ k4
      rw [pow_one]
      calc ε * |s| ≤ ε * (S0 * L) := by gcongr
        _ = _ := by ring
    obtain ⟨t5, t6⟩ := abs_le.1 t4
    rw [not_le, lt_abs] at hnear
    rcases hnear with h1 | h1
    · have h2 := hF1 x ⟨by linarith, hNY⟩
      have h3 : m ≤ m1 := min_le_left _ _
      refine ⟨fun _ => by rw [hδ1]; linarith, fun h4 => ?_⟩
      have : ε * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le (by linarith)
      rw [hu, mul_add] at h1; linarith
    · have h2 := hF2 x ⟨hN, by linarith⟩
      have h3 : m ≤ m2 := min_le_right _ _
      refine ⟨fun h4 => ?_, fun _ => by rw [hδ1]; linarith⟩
      have : 0 ≤ ε * v := mul_nonneg hε.le (by linarith)
      rw [hu, mul_add] at h1; linarith

end LittExact
