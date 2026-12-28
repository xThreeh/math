import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A function that goes up and then down, and the point where it is equal to its value `c` times farther

`threshold` is the only part of the comparison that depends on the shape of the function. `unimodal_of_kernel` gives the
shape for `y ↦ ∫ exp (-y p) k` when `k` changes its sign once along the level of `p`.
-/

open MeasureTheory Set Filter Topology

namespace LittThreshold

/-- For a continuous function that increases up to `m` and decreases from `m`, there is one `x > 0` with
`F x = F (c x)`; before it the farther value is larger, and after it every value from `c x` on is smaller. -/
theorem threshold {F : ℝ → ℝ} {m c : ℝ} (hm : 0 < m) (hc : 1 < c) (hF : ContinuousOn F (Ici 0))
    (hup : StrictMonoOn F (Icc 0 m)) (hdown : StrictAntiOn F (Ici m)) :
    ∃ x, 0 < x ∧ F x = F (c * x) ∧ (∀ x', x < x' → ∀ y, c * x' ≤ y → F y < F x') ∧
      ∀ x', 0 < x' → x' < x → F x' < F (c * x') := by
  have hc0 : 0 < c := by linarith
  have hmc : m / c < m := div_lt_self hm hc
  have hmc0 : 0 < m / c := div_pos hm hc0
  have hcont : ContinuousOn (fun x => F x - F (c * x)) (Icc (m / c) m) := by
    refine (hF.mono fun x hx => ?_).sub (hF.comp (by fun_prop) fun x hx => ?_)
    · exact hmc0.le.trans hx.1
    · exact mul_nonneg hc0.le (hmc0.le.trans hx.1)
  have h1 : F (m / c) - F (c * (m / c)) < 0 := by
    rw [mul_div_cancel₀ _ hc0.ne']
    exact sub_neg.2 (hup ⟨hmc0.le, hmc.le⟩ ⟨hm.le, le_rfl⟩ hmc)
  have h2 : 0 < F m - F (c * m) :=
    sub_pos.2 (hdown self_mem_Ici (show m ≤ c * m by nlinarith) (by nlinarith))
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hmc.le hcont ⟨h1.le, h2.le⟩
  have hx0 : F x = F (c * x) := sub_eq_zero.1 hx0
  have hxpos : 0 < x := hmc0.trans_le hx.1
  have hcx : m ≤ c * x := by
    have := mul_le_mul_of_nonneg_left hx.1 hc0.le
    rwa [mul_div_cancel₀ _ hc0.ne'] at this
  refine ⟨x, hxpos, hx0, fun x' hx' y hy => ?_, fun x' h0 hx' => ?_⟩
  · have hcx' : c * x < c * x' := by nlinarith
    have hy' : F y ≤ F (c * x') := by
      rcases hy.eq_or_lt with h | h
      · rw [h]
      · exact (hdown (show m ≤ c * x' by linarith) (show m ≤ y by linarith) h).le
    have h3 : F (c * x') < F (c * x) := hdown hcx (show m ≤ c * x' by linarith) hcx'
    rcases le_total x' m with h | h
    · have := hup ⟨hxpos.le, hx.2⟩ ⟨by linarith, h⟩ hx'
      linarith
    · exact hy'.trans_lt (hdown h (show m ≤ c * x' by linarith) (by nlinarith))
  · have hx'm : x' < m := hx'.trans_le hx.2
    rcases le_total (c * x') m with h | h
    · exact hup ⟨h0.le, hx'm.le⟩ ⟨by positivity, h⟩ (by nlinarith)
    · have h3 : F (c * x) < F (c * x') := hdown h hcx (by nlinarith)
      have h4 : F x' < F x := hup ⟨h0.le, hx'm.le⟩ ⟨hxpos.le, hx.2⟩ hx'
      linarith

/-- A function whose derivative is `e y * D y`, with `e > 0` and `D` strictly decreasing, that starts at `0`, is
positive and tends to `0`, increases up to some `m > 0` and then decreases, and its derivative is not `0` out of `m`. -/
theorem unimodal_of_deriv {F D e : ℝ → ℝ} (hF : ContinuousOn F (Ici 0))
    (hd : ∀ y, 0 < y → HasDerivAt F (e y * D y) y) (he : ∀ y, 0 < e y) (hD : StrictAntiOn D (Ioi 0))
    (hDc : ContinuousOn D (Ioi 0)) (h0 : F 0 = 0) (hpos : ∀ y, 0 < y → 0 < F y)
    (hlim : Tendsto F atTop (𝓝 0)) :
    ∃ m, 0 < m ∧ StrictMonoOn F (Icc 0 m) ∧ StrictAntiOn F (Ici m) ∧ (∀ y, 0 < y → y < m → 0 < deriv F y) ∧
      ∀ y, m < y → deriv F y < 0 := by
  -- `D` is positive somewhere and negative somewhere
  have hA : ∃ a, 0 < a ∧ 0 < D a := by
    by_contra h
    push Not at h
    have hanti : AntitoneOn F (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hF (fun y hy => ?_) fun y hy => ?_ <;>
        rw [interior_Ici] at hy
      · exact (hd y hy).differentiableAt.differentiableWithinAt
      · rw [(hd y hy).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (he y).le (h y hy)
    have := hanti self_mem_Ici (show (0:ℝ) ≤ 1 by norm_num) zero_le_one
    linarith [hpos 1 one_pos]
  have hB : ∃ b, 0 < b ∧ D b < 0 := by
    by_contra h
    push Not at h
    have hmono : MonotoneOn F (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hF (fun y hy => ?_) fun y hy => ?_ <;>
        rw [interior_Ici] at hy
      · exact (hd y hy).differentiableAt.differentiableWithinAt
      · rw [(hd y hy).deriv]
        exact mul_nonneg (he y).le (h y hy)
    have h1 : F 1 ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun y hy =>
      hmono (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ y by linarith) hy⟩)
    linarith [hpos 1 one_pos]
  obtain ⟨a, ha, hDa⟩ := hA
  obtain ⟨b, hb, hDb⟩ := hB
  have hab : a < b := by
    by_contra h
    rcases (not_lt.1 h).eq_or_lt with h | h
    · subst h; linarith
    · linarith [hD hb ha h]
  obtain ⟨m, hm, hDm⟩ := intermediate_value_Icc' hab.le
    (hDc.mono fun y hy => ha.trans_le hy.1) ⟨hDb.le, hDa.le⟩
  have hm0 : 0 < m := ha.trans_le hm.1
  refine ⟨m, hm0, ?_, ?_, fun y hy hym => ?_, fun y hy => ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 m) (hF.mono Icc_subset_Ici_self) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hd y hy.1).deriv]
    exact mul_pos (he y) (hDm ▸ hD hy.1 hm0 hy.2)
  · refine strictAntiOn_of_deriv_neg (convex_Ici m) (hF.mono (Ici_subset_Ici.2 hm0.le)) fun y hy => ?_
    rw [interior_Ici] at hy
    have hy0 : (0:ℝ) < y := hm0.trans hy
    rw [(hd y hy0).deriv]
    exact mul_neg_of_pos_of_neg (he y) (hDm ▸ hD hm0 hy0 hy)
  · rw [(hd y hy).deriv]
    exact mul_pos (he y) (hDm ▸ hD hy hm0 hym)
  · have hy0 : (0:ℝ) < y := hm0.trans hy
    rw [(hd y hy0).deriv]
    exact mul_neg_of_pos_of_neg (he y) (hDm ▸ hD hm0 hy0 hy)

end LittThreshold
