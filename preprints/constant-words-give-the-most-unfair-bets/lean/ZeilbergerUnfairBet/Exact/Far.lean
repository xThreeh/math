import ZeilbergerUnfairBet.Exact.Types

/-!
# All the pairs whose words are not near one of the best classes, on a bounded set of times
-/

open Finset Filter Topology Set

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q} {c : Fin q} {α β : ℝ}

theorem Gl_tendsto' (hq : 2 ≤ q) : Tendsto (Gl q) atTop (𝓝 (Gq q)) := Gl_tendsto hq

/-- `gap` is uniformly close for close parameters. -/
theorem unif (g0 : ℝ) {T0 e0 : ℝ} (hT0 : 0 < T0) (he0 : 0 < e0) (hα : 0 < α) (β : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ κ, 0 < κ ∧ ∀ g T e, |g - g0| < κ → |T - T0| < κ → |e - e0| < κ → ∀ x ∈ Icc α β,
      |gap g (Real.sqrt T) (x * e) - gap g0 (Real.sqrt T0) (x * e0)| < η := by
  let F : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun p x => gap p.1 (Real.sqrt p.2.1) (x * p.2.2)
  have hF : ∀ x ∈ Icc α β, ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => F z.1 z.2) ((g0, T0, e0), x) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hα hx.1
    have h1 := gap_continuousAt3 (g := g0) (T := Real.sqrt T0) (y := x * e0) (Real.sqrt_pos.2 hT0) (by positivity)
    refine ContinuousAt.comp (g := fun p : ℝ × ℝ × ℝ => gap p.1 p.2.1 p.2.2)
      (f := fun z : (ℝ × ℝ × ℝ) × ℝ => (z.1.1, Real.sqrt z.1.2.1, z.2 * z.1.2.2)) h1 ?_
    have : Continuous fun z : (ℝ × ℝ × ℝ) × ℝ => (z.1.1, Real.sqrt z.1.2.1, z.2 * z.1.2.2) := by fun_prop
    exact this.continuousAt
  have hev : ∀ᶠ p in 𝓝 ((g0, T0, e0) : ℝ × ℝ × ℝ), ∀ x ∈ Icc α β, |F p x - F (g0, T0, e0) x| < η := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    have h1 := hF x hx
    have h2 : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => F (g0, T0, e0) z.2) ((g0, T0, e0), x) :=
      ContinuousAt.comp (f := fun z : (ℝ × ℝ × ℝ) × ℝ => (((g0, T0, e0) : ℝ × ℝ × ℝ), z.2)) (g := fun z => F z.1 z.2) (hF x hx) (by fun_prop)
    have h3 := (h1.sub h2).abs
    refine h3.eventually (gt_mem_nhds ?_)
    simpa using hη
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r, hr, fun g T e h1 h2 h3 x hx => hball (y := (g, T, e)) ?_ x hx⟩
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt h1 (max_lt h2 h3)

/-- The conjectured function for a finite length is close to the limit. -/
theorem unif_J (hq : 2 ≤ q) {E : ℝ} (hE : 0 < E) (hα : 0 < α) (β : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ l in atTop, ∀ x ∈ Icc α β, |gap (Gl q l) (1 + Gl q l) (x * E) - Jq q (E * x)| < η := by
  have hG := Gq_pos hq
  obtain ⟨κ, hκ, h⟩ := unif (Gq q) (T0 := (1 + Gq q) ^ 2) (by positivity) hE hα β hη
  have t1 : Tendsto (Gl q) atTop (𝓝 (Gq q)) := Gl_tendsto' hq
  have t2 : Tendsto (fun l => (1 + Gl q l) ^ 2) atTop (𝓝 ((1 + Gq q) ^ 2)) := (t1.const_add 1).pow 2
  filter_upwards [(Metric.tendsto_nhds.1 t1) κ hκ, (Metric.tendsto_nhds.1 t2) κ hκ] with l h1 h2 x hx
  rw [Real.dist_eq] at h1 h2
  have h0 : 0 ≤ Gl q l := by
    refine Finset.sum_nonneg fun s _ => ?_
    split_ifs <;> positivity
  have := h _ _ E h1 h2 (by simpa using hκ) x hx
  rw [Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)] at this
  rw [mul_comm E x]; exact this

/-- The same with the largest `E` for the finite length. -/
theorem unif_top (hq : 2 ≤ q) (hα : 0 < α) (β : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ l in atTop, ∀ x ∈ Icc α β, |gap (Gl q l) (1 + Gl q l) (x * (1 + Gl q l)) - Jq q ((1 + Gq q) * x)| < η := by
  have hG := Gq_pos hq
  obtain ⟨κ, hκ, h⟩ := unif (Gq q) (T0 := (1 + Gq q) ^ 2) (e0 := 1 + Gq q) (by positivity) (by positivity) hα β hη
  have t1 : Tendsto (Gl q) atTop (𝓝 (Gq q)) := Gl_tendsto hq
  have t2 : Tendsto (fun l => (1 + Gl q l) ^ 2) atTop (𝓝 ((1 + Gq q) ^ 2)) := (t1.const_add 1).pow 2
  filter_upwards [(Metric.tendsto_nhds.1 t1) κ hκ, (Metric.tendsto_nhds.1 t2) κ hκ] with l h1 h2 x hx
  rw [Real.dist_eq] at h1 h2
  have h0 : 0 ≤ Gl q l := by
    refine Finset.sum_nonneg fun s _ => ?_
    split_ifs <;> positivity
  have := h _ _ (1 + Gl q l) h1 h2 (by rw [show 1 + Gl q l - (1 + Gq q) = Gl q l - Gq q by ring]; exact h1) x hx
  rw [Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)] at this
  rw [mul_comm (1 + Gq q) x]; exact this

theorem half_pow_tendsto (n : ℕ) : Tendsto (fun l : ℕ => ((1:ℝ) / 2) ^ (l - n)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_sub_atTop_nat n)

/-- The parameters of a pair with a constant word and small `U`, `P`, `Q`, or with one of `P`, `Q` large. -/
theorem params (hq : 2 ≤ q) (hB : ∀ i < l, B i = c) {t e κ : ℝ} (ht : 0 ≤ t) (htk : 20 * t ≤ κ) (hh : |Gl q l - Gq q| ≤ κ / 20)
    (hκ : 0 < κ) (hU : vv l A A ≤ t) (hPQ : vv l B A * vv l A B ≤ t) (he : |1 + Gl q l - vv l B A - vv l A B - e| ≤ κ / 2) :
    |gW l A B - Gq q| < κ ∧ |tW l A B - (1 + Gq q) ^ 2| < κ ∧ |eW l A B - e| < κ := by
  have hU0 := vv_nonneg l A A
  have hP := mul_nonneg (vv_nonneg l B A) (vv_nonneg l A B)
  have hV := vv_const (q := q) hB
  have hh1 := Gl_lt_one hq l
  have hG := Gq_pos hq
  have hG1 := Gq_le hq
  have hUh : vv l A A ≤ Gl q l := vv_le l A A
  rw [abs_le] at hh he
  refine ⟨?_, ?_, ?_⟩
  · rw [gW, hV, abs_lt]; constructor <;> linarith
  · rw [tW, hV]
    set D := vv l A A + Gl q l - Gq q with hD
    have d1 : |D| ≤ 2 * (κ / 20) := by rw [abs_le]; constructor <;> linarith
    have e1 : (1 + vv l A A + Gl q l) ^ 2 - 4 * (vv l B A * vv l A B) - (1 + Gq q) ^ 2 =
        D * (2 + Gq q + vv l A A + Gl q l) - 4 * (vv l B A * vv l A B) := by rw [hD]; ring
    have d2 : |D * (2 + Gq q + vv l A A + Gl q l)| ≤ 2 * (κ / 20) * 5 := by
      rw [abs_mul]
      refine mul_le_mul d1 ?_ (abs_nonneg _) (by positivity)
      rw [abs_le]; constructor <;> linarith
    rw [abs_le] at d2
    rw [e1, abs_lt]; constructor <;> linarith
  · rw [eW, hV, abs_lt]; constructor <;> linarith

/-- The symmetric quantities. -/
theorem rv_values (l : ℕ) (A B : ℕ → Fin q) : gW l (rv l A) (rv l B) = gW l A B ∧ tW l (rv l A) (rv l B) = tW l A B ∧
    eW l (rv l A) (rv l B) = eW l A B := by
  simp only [gW, tW, eW, vv_rv]
  refine ⟨trivial, by ring, by ring⟩

theorem far_cls (hq : 2 ≤ q) (hα : 0 < α) (β : ℝ) (i : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ l in atTop, ∀ A B : ℕ → Fin q, ∀ c, (∀ i < l, B i = c) → Cls l i A c → ∀ x ∈ Icc α β,
      |gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) - Jq q (En q i * x)| < η := by
  have hG := Gq_pos hq
  have hE := En_one_le hq i
  obtain ⟨κ, hκ, h⟩ := unif (Gq q) (T0 := (1 + Gq q) ^ 2) (by positivity) (show 0 < En q i by linarith) hα β hη
  filter_upwards [(Metric.tendsto_nhds.1 (Gl_tendsto' hq)) (κ / 20) (by positivity), eventually_gt_atTop (2 * i),
    (half_pow_tendsto (i + 1)).eventually (ge_mem_nhds (show 0 < κ / 20 by positivity))] with l h1 h2 h3 A B c hB hc x hx
  rw [Real.dist_eq] at h1
  obtain ⟨v1, v2, v3, v4⟩ := hc.values hq hB h2
  rw [show l - i - 1 = l - (i + 1) by omega] at v4
  have hU0 := vv_nonneg l A A
  have hh1 := Gl_lt_one hq l
  have hP1 : vv l B A ≤ 1 := (vv_le l B A).trans hh1.le
  have hP0 := vv_nonneg l B A
  have ht : (0:ℝ) ≤ (1 / 2) ^ (l - (i + 1)) := by positivity
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1.le
  obtain ⟨a, b, d⟩ := params (e := En q i) hq hB ht (by linarith) h1.le hκ v4 (by rw [v3]; nlinarith) (by
    rw [v2, v3, abs_le]; constructor <;> linarith)
  have := h _ _ _ a b d x hx
  rwa [Real.sqrt_sq (show 0 ≤ 1 + Gq q by linarith), mul_comm x (En q i)] at this

/-- The pairs without short overlaps. -/
theorem far_small (hq : 2 ≤ q) (hα : 0 < α) (β : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ K, ∀ᶠ l in atTop, ∀ A B : ℕ → Fin q, ∀ c, (∀ i < l, B i = c) →
      (∀ s, 0 < s → s < l → s ≤ K → ¬ Shift l B A s ∧ ¬ Shift l A B s ∧ ¬ Shift l A A s) → ∀ x ∈ Icc α β,
      |gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) - Jq q ((1 + Gq q) * x)| < η := by
  have hG := Gq_pos hq
  obtain ⟨κ, hκ, h⟩ := unif (Gq q) (T0 := (1 + Gq q) ^ 2) (by positivity) (show 0 < 1 + Gq q by linarith) hα β hη
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < κ / 20 by positivity) (show (1:ℝ) / 2 < 1 by norm_num)
  refine ⟨K, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 (Gl_tendsto' hq)) (κ / 20) (by positivity)] with l h1 A B c hB hs x hx
  rw [Real.dist_eq] at h1
  have key : ∀ u v : ℕ → Fin q, (∀ s, 0 < s → s < l → s ≤ K → ¬ Shift l u v s) → vv l u v ≤ (1 / 2) ^ K := fun u v h =>
    vv_le_tail hq fun s a b d => by by_contra hc; exact h s a b (by omega) d
  have v1 := key B A fun s a b d => (hs s a b d).1
  have v2 := key A B fun s a b d => (hs s a b d).2.1
  have v3 := key A A fun s a b d => (hs s a b d).2.2
  have p1 := vv_nonneg l B A
  have p2 := vv_nonneg l A B
  have p3 : vv l A B ≤ 1 := (vv_le l A B).trans (Gl_lt_one hq l).le
  obtain ⟨h2, h2'⟩ := abs_le.1 h1.le
  obtain ⟨a, b, d⟩ := params (e := 1 + Gq q) hq hB (p1.trans v1) (by linarith) h1.le hκ v3 (by nlinarith) (by
    rw [abs_le]; constructor <;> linarith)
  have := h _ _ _ a b d x hx
  rwa [Real.sqrt_sq (show 0 ≤ 1 + Gq q by linarith), mul_comm x (1 + Gq q)] at this

theorem tW_const (hq : 2 ≤ q) (hB : ∀ i < l, B i = c) : (1 + Gl q l) ^ 2 ≤ tW l A B ∧ tW l A B ≤ (1 + Gl q l + vv l A A) ^ 2 := by
  have hU := vv_nonneg l A A
  have hP := vv_nonneg l B A
  have hQ := vv_nonneg l A B
  have hh1 := Gl_lt_one hq l
  obtain ⟨c1, -⟩ := const_exact hq hB (A := A)
  have hUh : vv l A A ≤ Gl q l := vv_le l A A
  rw [tW, vv_const hB]
  constructor
  · nlinarith
  · nlinarith [mul_nonneg hP hQ]

/-- The periodic words. -/
theorem far_period (hq : 2 ≤ q) {p : ℕ} (hp2 : 2 ≤ p) : ∃ δ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ l in atTop, ∀ A B : ℕ → Fin q, ∀ c,
    (∀ i < l, B i = c) → (∃ i < l, A i ≠ c) → MinPeriod l A p → ∀ x, 0 < x →
      gap (gW l A B) (Real.sqrt (tW l A B)) (x * eW l A B) ≤ (1 - δ) * gap (Gl q l) (1 + Gl q l) (x * En q (p - 1)) := by
  have hp : 0 < p := by omega
  obtain ⟨hy0, hy1⟩ := inv_bounds hq
  have hG := Gq_pos hq
  have hG1 := Gq_le hq
  set y := (q:ℝ)⁻¹ with hy
  set G := Gq q with hGd
  have hyp : y ^ p < 1 := pow_lt_one₀ hy0.le (by linarith) hp.ne'
  have hyp0 : 0 < y ^ p := by positivity
  set u := up q p with hu
  have hu0 : 0 < u := div_pos hyp0 (by linarith)
  have hu1 : (1 + u) * (1 - y ^ p) = 1 := by
    rw [hu, up, ← hy]; have : 1 - y ^ p ≠ 0 := by linarith
    field_simp; ring
  have hyG : (1 + G) * (1 - y) = 1 := by
    have := En_eq hq 0
    rw [En_zero, zero_add, pow_one] at this; exact this.symm
  have hyG2 : G / (1 + G) = y := by rw [div_eq_iff (by linarith)]; linarith
  have huG : u ≤ 1 / 3 := by
    have h1 : y ^ p ≤ (1 / 2) ^ 2 :=
      (pow_le_pow_of_le_one hy0.le (by linarith : y ≤ 1) hp2).trans (pow_le_pow_left₀ hy0.le hy1 2)
    rw [hu, up, ← hy, div_le_iff₀ (by linarith)]; linarith
  set E' := En q (p - 1) with hE'd
  have hE' : E' * (1 + u) = 1 + G := by
    rw [hE'd, En_eq hq, Nat.sub_add_cancel hp, ← hy, mul_assoc, mul_comm (1 - y ^ p), hu1, mul_one]
  have hE'0 : 0 < E' := lt_of_lt_of_le one_pos (En_one_le hq _)
  let e : ℝ × ℝ × ℝ × ℝ → ℝ := fun v => (1 + v.1) ^ 2 * (1 + v.1 + v.2.1 - v.2.2.2) / ((1 + v.1 + v.2.1) ^ 2 - 4 * v.2.2.1)
  let k : ℝ × ℝ × ℝ × ℝ → ℝ := fun v => 1 - v.2.1 * v.1 / (1 + v.1) * (1 - v.2.1 / 2)
  set v0 : ℝ × ℝ × ℝ × ℝ := (G, u, 0, 0) with hv0
  have he0 : e v0 = (1 + G) ^ 2 / (1 + G + u) := by
    have : 1 + G + u ≠ 0 := by positivity
    simp only [e, hv0]; field_simp; ring
  have n1 : Continuous fun v : ℝ × ℝ × ℝ × ℝ => (1 + v.1) ^ 2 * (1 + v.1 + v.2.1 - v.2.2.2) := by fun_prop
  have n2 : Continuous fun v : ℝ × ℝ × ℝ × ℝ => (1 + v.1 + v.2.1) ^ 2 - 4 * v.2.2.1 := by fun_prop
  have n3 : Continuous fun v : ℝ × ℝ × ℝ × ℝ => v.2.1 * v.1 := by fun_prop
  have n4 : Continuous fun v : ℝ × ℝ × ℝ × ℝ => 1 + v.1 := by fun_prop
  have n5 : Continuous fun v : ℝ × ℝ × ℝ × ℝ => 1 - v.2.1 / 2 := by fun_prop
  have z1 : (1 + v0.1 + v0.2.1) ^ 2 - 4 * v0.2.2.1 ≠ 0 := by
    have : 0 < (1 + G + u) ^ 2 := by positivity
    have e1 : (1 + v0.1 + v0.2.1) ^ 2 - 4 * v0.2.2.1 = (1 + G + u) ^ 2 := by rw [hv0]; ring
    rw [e1]; exact this.ne'
  have z2 : 1 + v0.1 ≠ 0 := by rw [hv0]; simp only; exact ne_of_gt (by linarith)
  have c1 : ContinuousAt e v0 := n1.continuousAt.div n2.continuousAt z1
  have c2 : ContinuousAt k v0 := continuousAt_const.sub ((n3.continuousAt.div n4.continuousAt z2).mul n5.continuousAt)
  -- the two strict inequalities at the limit
  have a1 : E' < e v0 := by
    rw [he0, lt_div_iff₀ (by positivity)]
    have : E' * (1 + G + u) * (1 + u) < (1 + G) ^ 2 * (1 + u) := by
      calc _ = E' * (1 + u) * (1 + G + u) := by ring
        _ = (1 + G) * (1 + G + u) := by rw [hE']
        _ < _ := by nlinarith [mul_pos hu0 hG, mul_pos (mul_pos hu0 hG) hG]
    exact lt_of_mul_lt_mul_right this (by linarith)
  have a2 : k v0 * e v0 < E' := by
    have hk : k v0 = 1 - u * y * (1 - u / 2) := by simp only [k, hv0]; rw [mul_div_assoc, hyG2]
    rw [he0, hk, mul_div_assoc', div_lt_iff₀ (by positivity)]
    have e1 : 1 + G + u = (1 + G) * (1 + u * (1 - y)) := by linear_combination (-u) * hyG
    have : (1 - u * y * (1 - u / 2)) * (1 + G) ^ 2 * (1 + u) < E' * (1 + G + u) * (1 + u) := by
      calc _ = (1 + G) ^ 2 * ((1 - u * y * (1 - u / 2)) * (1 + u)) := by ring
        _ < (1 + G) ^ 2 * (1 + u * (1 - y)) := by
            refine mul_lt_mul_of_pos_left ?_ (by positivity)
            have h : 0 < u * y * (u / 2 - u ^ 2 / 2) := by
              have : 0 < u / 2 - u ^ 2 / 2 := by nlinarith
              positivity
            nlinarith
        _ = E' * (1 + u) * (1 + G + u) := by rw [hE', e1]; ring
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right this (by linarith)
  have a3 : 1 / 2 < k v0 := by
    have hk : k v0 = 1 - u * y * (1 - u / 2) := by simp only [k, hv0]; rw [mul_div_assoc, hyG2]
    rw [hk]
    have : u * y ≤ 1 / 3 * (1 / 2) := by gcongr
    have h2 : 0 < u * y := by positivity
    nlinarith
  have ev0 : 0 < e v0 := hE'0.trans a1
  set δ := (E' - k v0 * e v0) / (2 * E') with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by linarith)]
    have : 0 < k v0 * e v0 := mul_pos (by linarith) ev0
    linarith
  have hδe : (1 - δ) * E' = (E' + k v0 * e v0) / 2 := by rw [hδ]; field_simp; ring
  refine ⟨δ, hδ0, hδ1, ?_⟩
  have hev : ∀ᶠ v in 𝓝 v0, E' < e v ∧ k v * e v < (1 - δ) * E' ∧ 1 / 2 < k v :=
    (c1.eventually (lt_mem_nhds a1)).and (((c2.mul c1).eventually (gt_mem_nhds (show k v0 * e v0 < _ by rw [hδe]; linarith))).and (c2.eventually (lt_mem_nhds a3)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [(Metric.tendsto_nhds.1 (Gl_tendsto' hq)) r hr, (Metric.tendsto_nhds.1 (up_tendsto hq hp)) (r / 2) (by positivity),
    (half_pow_tendsto p).eventually (gt_mem_nhds (show 0 < r / 2 by positivity)), eventually_ge_atTop p] with l h1 h2 h3 h4 A B c hB hA hp' x hx
  rw [Real.dist_eq] at h1 h2
  have hh1 := Gl_lt_one hq l
  have hP0 := vv_nonneg l B A
  have hQ0 := vv_nonneg l A B
  have hU0 := vv_nonneg l A A
  have hQ1 := vv_le l A B
  obtain ⟨p1, p2⟩ := period_cross hq hp hp'.2.1 h4 hB hA
  have p3 := period_vv hq hp' h4
  have hh0 : 0 < Gl q l := by
    have hl2 : 2 ≤ l := by omega
    refine lt_of_lt_of_le hy0 ?_
    have := Finset.single_le_sum (f := fun s => if 0 < s then ((q:ℝ)⁻¹) ^ s else 0) (fun s _ => by split_ifs <;> positivity)
      (Finset.mem_range.2 (show 1 < l by omega))
    simpa [Gl] using this
  rw [← hu] at h2
  have hd : |vv l A A - u| < r := by
    have := abs_sub_le (vv l A A) (∑ s ∈ Finset.range l, if 0 < s ∧ p ∣ s then ((q:ℝ)⁻¹) ^ s else 0) u
    linarith
  obtain ⟨b1, b2, b3⟩ := hball (y := (Gl q l, vv l A A, vv l B A * vv l A B, vv l B A + vv l A B)) (by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg (mul_nonneg hP0 hQ0), abs_of_nonneg (add_nonneg hP0 hQ0)]
    have h5 := mul_le_mul_of_nonneg_left (hQ1.trans hh1.le) hP0
    exact max_lt h1 (max_lt hd (max_lt (by linarith) (by linarith))))
  obtain ⟨t1, t2⟩ := tW_const hq hB (A := A)
  have hUh : vv l A A ≤ Gl q l := vv_le l A A
  have hE : 0 ≤ eW l A B := by
    obtain ⟨-, c2⟩ := const_exact hq hB (A := A)
    rw [eW, vv_const hB]; linarith
  have hgW : gW l A B = Gl q l - vv l A A := by rw [gW, vv_const hB]
  have key := gap_const hU0 hUh hh0 hh1 t1 t2 hE hx.le
  rw [← hgW] at key
  have he : (1 + Gl q l) ^ 2 * eW l A B / tW l A B = e (Gl q l, vv l A A, vv l B A * vv l A B, vv l B A + vv l A B) := by
    simp only [e]; rw [eW, tW, vv_const hB]; congr 1 <;> ring
  rw [he] at key
  exact key.trans (gap_far hh0.le hh1 (le_trans (by norm_num : (0:ℝ) ≤ 1 / 2) b3.le) hE'0 hx b1.le b2.le)

end LittExact
