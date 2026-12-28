import ZeilbergerUnfairBet.Exact.Second

/-!
# Continuity of `gap` in all its variables
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

theorem gap_continuousAt3 {g T y : ℝ} (hT : 0 < T) (hy : 0 < y) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => gap p.1 p.2.1 p.2.2) (g, T, y) := by
  have hU : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (g, T, y), 0 < p.2.1 ∧ 0 < p.2.2 :=
    (((continuous_fst.comp continuous_snd).continuousAt (x := (g, T, y))).eventually (lt_mem_nhds hT)).and
      (((continuous_snd.comp continuous_snd).continuousAt (x := (g, T, y))).eventually (lt_mem_nhds hy))
  unfold gap
  refine ContinuousAt.mul continuousAt_const ?_
  refine continuousAt_of_dominated (bound := fun _ => 2) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun p => Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [hU] with p hp
    refine Eventually.of_forall fun s => ?_
    have h1 : ∀ c : ℝ, |Real.exp (-(p.2.2 * (4 / (p.2.1 ^ 2 + c ^ 2 * s ^ 2))))| ≤ 1 := fun c => by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      have := hp.1; have := hp.2; positivity
    exact (abs_sub _ _).trans (by linarith [h1 (1 + p.1), h1 (1 - p.1)])
  · refine Eventually.of_forall fun s => ?_
    have : ∀ b : ℝ → ℝ, Continuous b →
        ContinuousAt (fun p : ℝ × ℝ × ℝ => Real.exp (-(p.2.2 * (4 / (p.2.1 ^ 2 + b p.1 ^ 2 * s ^ 2))))) (g, T, y) := by
      intro b hb
      have hc : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 ^ 2 + b p.1 ^ 2 * s ^ 2 := by fun_prop
      have hne : (g, T, y).2.1 ^ 2 + b (g, T, y).1 ^ 2 * s ^ 2 ≠ 0 := by simp only; positivity
      refine Real.continuous_exp.continuousAt.comp ?_
      exact ContinuousAt.neg ((continuous_snd.comp continuous_snd).continuousAt.mul (ContinuousAt.div continuousAt_const hc.continuousAt hne))
    exact (this (fun g => 1 + g) (by fun_prop)).sub (this (fun g => 1 - g) (by fun_prop))

theorem gap_continuousAt_y {g T y : ℝ} (hT : 0 < T) (hy : 0 < y) : ContinuousAt (gap g T) y :=
  ContinuousAt.comp (f := fun y : ℝ => (g, T, y)) (gap_continuousAt3 hT hy) (by fun_prop)

end LittExact
