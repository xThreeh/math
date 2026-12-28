import ZeilbergerUnfairBet.Threshold.Margin
import ZeilbergerUnfairBet.Threshold.TwoLetters

/-!
# The margin for all the words of a large length
-/

open MeasureTheory Set Filter Topology

namespace LittThreshold

/-- `x` is the threshold for the parameters `G` and `c`. -/
def IsThr (G c x : ℝ) : Prop :=
  0 < x ∧ gap G (1 + G) x = gap G (1 + G) (c * x) ∧
    (∀ x', x < x' → ∀ y, c * x' ≤ y → gap G (1 + G) y < gap G (1 + G) x') ∧
    ∀ x', 0 < x' → x' < x → gap G (1 + G) x' < gap G (1 + G) (c * x')

theorem exists_thr {G c : ℝ} (h0 : 0 < G) (h1 : G ≤ 1) (hc : 1 < c) : ∃ x, IsThr G c x := by
  obtain ⟨hF, _, m, hm, hup, hdown, -⟩ := gap_unimodal h0 h1
  exact threshold hm hc hF hup hdown

theorem margin {G c x0 ε : ℝ} (h0 : 0 < G) (h1 : G ≤ 1) (hc : 1 < c) (hx0 : IsThr G c x0) (hε : 0 < ε) :
    ∃ η δ, 0 < η ∧ 0 < δ ∧ ∀ h, G - δ < h → h < G → ∀ x, x0 + ε ≤ x → ∀ E, c - δ ≤ E →
      gap h (1 + h) (x * E) + η / Real.sqrt x ≤ gap h (1 + h) x := by
  obtain ⟨hx00, -, hthr, -⟩ := hx0
  have hx1 : 0 < x0 + ε := by linarith
  obtain ⟨κ, hκ, hlow⟩ := gap_lower (show 0 < G / 2 by linarith) hx1
  obtain ⟨X, θ, hX, hθ0, hθ1, htail⟩ := gap_tail (show 0 < G / 2 by linarith) (show 1 < (1 + c) / 2 by linarith)
  set E1 := (16 / κ) ^ 2 with hE1
  have hE10 : 0 < E1 := by positivity
  set K : Set (ℝ × ℝ) := Icc (x0 + ε) (max X (x0 + ε)) ×ˢ Icc 1 (max E1 1) with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(x0 + ε, 1), ⟨le_rfl, le_max_right _ _⟩, ⟨le_rfl, le_max_right _ _⟩⟩
  let f : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p k => gap p.1 (1 + p.1) k.1 - gap p.1 (1 + p.1) (k.1 * ((c - p.2) * k.2))
  have hf : ∀ k ∈ K, ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => f z.1 z.2) ((G, 0), k) := by
    intro k hk
    have k1 : 0 < k.1 := lt_of_lt_of_le hx1 hk.1.1
    have k2 : 0 < k.2 := lt_of_lt_of_le one_pos hk.2.1
    have a1 : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.1)) ((G, 0), k) := by fun_prop
    have a2 : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.1 * ((c - z.1.2) * z.2.2))) ((G, 0), k) := by fun_prop
    have b1 := gap_continuousAt (h := G) (y := k.1) (by linarith) k1
    have b2 := gap_continuousAt (h := G) (y := k.1 * ((c - 0) * k.2)) (by linarith) (by rw [sub_zero]; positivity)
    exact (ContinuousAt.comp (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.1)) b1 a1).sub
      (ContinuousAt.comp (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.1 * ((c - z.1.2) * z.2.2))) b2 a2)
  have hf0 : ContinuousOn (f (G, 0)) K := fun k hk =>
    ((hf k hk).comp (f := fun k : ℝ × ℝ => (((G, 0) : ℝ × ℝ), k)) (by fun_prop)).continuousWithinAt
  obtain ⟨k0, hk0, hmin⟩ := hKc.exists_isMinOn hKne hf0
  have hpos : ∀ k ∈ K, 0 < f (G, 0) k := by
    intro k hk
    have k1 : 0 < k.1 := lt_of_lt_of_le hx1 hk.1.1
    refine sub_pos.2 (hthr k.1 (by linarith [hk.1.1]) _ ?_)
    simp only [sub_zero]
    have := hk.2.1
    have h3 : 0 < k.1 * c := by positivity
    nlinarith
  set m := f (G, 0) k0 / 2 with hm
  have hm0 : 0 < m := by have := hpos k0 hk0; positivity
  have hev : ∀ᶠ p in 𝓝 ((G, 0) : ℝ × ℝ), ∀ k ∈ K, m < f p k := by
    refine hKc.eventually_forall_of_forall_eventually fun k hk => ?_
    refine (hf k hk).eventually (lt_mem_nhds ?_)
    have h3 : f (G, 0) k0 ≤ f (G, 0) k := hmin hk
    have h4 := hpos k0 hk0
    simp only; linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min (r / 2) (min (G / 2) ((c - 1) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have d1 : δ ≤ r / 2 := min_le_left _ _
  have d2 : δ ≤ G / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ (c - 1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set s0 := Real.sqrt (x0 + ε) with hs0
  have hs00 : 0 < s0 := Real.sqrt_pos.2 hx1
  refine ⟨min (m * s0) (min (κ / 2) ((1 - θ) * κ)), δ, lt_min (by positivity) (lt_min (by positivity) (mul_pos (by linarith) hκ)), hδ0,
    fun h hh1 hh2 x hx E hE => ?_⟩
  set η := min (m * s0) (min (κ / 2) ((1 - θ) * κ))
  have n1 : η ≤ m * s0 := min_le_left _ _
  have n2 : η ≤ κ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have n3 : η ≤ (1 - θ) * κ := (min_le_right _ _).trans (min_le_right _ _)
  have hx' : 0 < x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx'
  have hh0 : G / 2 ≤ h := by linarith
  have hhl : h < 1 := by linarith
  have hE0 : 0 < E := by linarith
  have hl := hlow h hh0 hhl x hx
  rcases le_total X x with hc1 | hc1
  · have := htail h hh0 hhl x hc1 E (by linarith)
    have h5 : η / Real.sqrt x ≤ (1 - θ) * (κ / Real.sqrt x) := by rw [← mul_div_assoc]; gcongr
    have h6 : (1 - θ) * (κ / Real.sqrt x) ≤ (1 - θ) * gap h (1 + h) x := mul_le_mul_of_nonneg_left hl (by linarith)
    linarith
  rcases le_total E1 E with hc2 | hc2
  · have h5 := gap_le_small (g := h) (T2 := (1 + h) ^ 2) (E := E) (x := x) (by linarith) hhl (pow_pos (by linarith) 2) hE0 hx'
    rw [Real.sqrt_sq (by linarith)] at h5
    have h6 : 16 / κ ≤ Real.sqrt E := Real.le_sqrt_of_sq_le hc2
    have h7 : 8 * h / Real.sqrt (E * x) ≤ (κ / 2) / Real.sqrt x := by
      rw [Real.sqrt_mul hE0.le, ← div_div]
      refine div_le_div_of_nonneg_right ?_ hsx.le
      rw [div_le_iff₀ (lt_of_lt_of_le (show 0 < 16 / κ by positivity) h6)]
      calc 8 * h ≤ κ / 2 * (16 / κ) := by field_simp; linarith
        _ ≤ _ := by gcongr
    have h8 : η / Real.sqrt x ≤ (κ / 2) / Real.sqrt x := by gcongr
    have h9 : κ / Real.sqrt x = (κ / 2) / Real.sqrt x + (κ / 2) / Real.sqrt x := by ring
    linarith
  · have hcd : 1 < c - δ := by linarith
    have h5 := hball (y := (h, δ)) (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      constructor
      · rw [abs_lt]; constructor <;> simp only <;> linarith
      · simp only [sub_zero]; rw [abs_of_pos hδ0]; linarith) (x, E / (c - δ)) (by
      refine ⟨⟨hx, hc1.trans (le_max_left _ _)⟩, ⟨?_, ?_⟩⟩
      · simp only; rw [le_div_iff₀ (by linarith)]; linarith
      · simp only; exact ((div_le_self hE0.le hcd.le).trans hc2).trans (le_max_left _ _))
    simp only [f] at h5
    rw [mul_div_cancel₀ _ (by linarith : c - δ ≠ 0)] at h5
    have h6 : η / Real.sqrt x ≤ m := by
      rw [div_le_iff₀ hsx]
      refine n1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) hm0.le)
    linarith

/-- With two letters the threshold is at least `6 / 5`. -/
theorem thr_two {x : ℝ} (hx : IsThr 1 (3 / 2) x) : 6 / 5 ≤ x := by
  by_contra h
  push Not at h
  exact lt_asymm two_lt (hx.2.2.1 (6 / 5) h (9 / 5) (by norm_num))

end LittThreshold
