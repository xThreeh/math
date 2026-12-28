import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

section

open Finset

namespace LittThreshold

/-- The number of times that `A` occurs in `w`. -/
def occ {q l n : ℕ} (A : Fin l → Fin q) (w : Fin n → Fin q) : ℕ :=
  #{i : Fin n | ∃ h : i.val + l ≤ n, ∀ j : Fin l, w ⟨i.val + j.val, by omega⟩ = A j}

/-- The probability that `A` wins less the probability that `B` wins, for a uniform word of length `n`. -/
noncomputable def bias {q l : ℕ} (n : ℕ) (A B : Fin l → Fin q) : ℝ :=
  ((#{w : Fin n → Fin q | occ B w < occ A w} : ℝ) - #{w : Fin n → Fin q | occ A w < occ B w}) / (q : ℝ) ^ n

variable {q : ℕ} [NeZero q]

end LittThreshold

end

section

open Finset Filter Topology MeasureTheory

namespace LittThreshold

/-- The pair is one of the most unfair ones at time `n`. -/
def MostUnfair {q l : ℕ} (n : ℕ) (A B : Fin l → Fin q) : Prop :=
  A ≠ B ∧ ∀ A' B' : Fin l → Fin q, A' ≠ B' → |bias n A' B'| ≤ |bias n A B|

/-- `B = c c … c` and `A = d c … c` or `A = c … c d`, with `c ≠ d`. -/
def LittPair {q l : ℕ} (A B : Fin l → Fin q) : Prop :=
  ∃ c d : Fin q, c ≠ d ∧ (∀ i, B i = c) ∧
    ((∀ i : Fin l, A i = if i.val = 0 then d else c) ∨ ∀ i : Fin l, A i = if i.val + 1 = l then d else c)

/-- From `n` on, the most unfair bets are the conjectured ones, in any order, and no other. -/
def settled (q l n : ℕ) : Prop :=
  ∀ m, n ≤ m → ∀ A B : Fin l → Fin q, MostUnfair m A B ↔ LittPair A B ∨ LittPair B A

/-- The first time from which the bets are settled. -/
noncomputable def n0 (q l : ℕ) : ℕ := sInf {n | settled q l n}

/-- The limit function of the conjectured bet, with `G = 1 / (q - 1)`. -/
noncomputable def J (q : ℕ) (x : ℝ) : ℝ :=
  1 / (2 * Real.pi) * ∫ s : ℝ,
    (Real.exp (-(4 * x / ((1 + 1 / ((q:ℝ) - 1)) ^ 2 * (1 + s ^ 2)))) -
      Real.exp (-(4 * x / ((1 + 1 / ((q:ℝ) - 1)) ^ 2 + (1 - 1 / ((q:ℝ) - 1)) ^ 2 * s ^ 2)))) / (1 + s ^ 2)

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- **The threshold in Litt's game.** For every alphabet of `q ≥ 2` letters there is one and only one `x > 0` with
`J q x = J q ((1 + 1 / q) x)`. For long words the bets are settled from some time on, and the first such time divided by
`q ^ l` tends to `x`. -/
theorem litt_threshold (q : ℕ) (hq : 2 ≤ q) :
    ∃ x : ℝ, (0 < x ∧ J q x = J q ((1 + 1 / (q:ℝ)) * x)) ∧ (∀ y : ℝ, 0 < y → J q y = J q ((1 + 1 / (q:ℝ)) * y) → y = x) ∧
      (∀ᶠ l in atTop, ∃ n, settled q l n) ∧ Tendsto (fun l => (n0 q l : ℝ) / (q:ℝ) ^ l) atTop (𝓝 x) := by
  sorry

end LittThreshold

end
