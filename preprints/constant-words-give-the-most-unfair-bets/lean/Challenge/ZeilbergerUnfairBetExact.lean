import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Combinatorics.Colex

section

open Finset PowerSeries

namespace LittThreshold

variable {q : ℕ} [NeZero q] (l : ℕ) (A B : ℕ → Fin q)

/-- The point of the unit circle with `τ = cot (θ / 2) / 2`. -/
noncomputable def pt (τ : ℝ) : ℂ := (2 * Complex.I * τ - 1) / (2 * Complex.I * τ + 1)

/-- `1 / 2 + i τ`. -/
noncomputable def hp (τ : ℝ) : ℂ := 1 / 2 + Complex.I * τ

end LittThreshold

end

/- Lean gives a name to the small proofs inside a definition, such as `2 ≤ 4` for the numeral `4`, and uses it again in the rest of the file.
The library has these definitions in separate files, so the names are forgotten here at the end of each part. -/
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open Finset MeasureTheory Filter Topology

namespace LittThreshold

/-- `τ / (τ ^ 2 + 1 / 4)`. -/
noncomputable def wgt (τ : ℝ) : ℝ := τ / (τ ^ 2 + 1 / 4)

variable {q : ℕ} [NeZero q]

end LittThreshold

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

/-- `(π i)⁻¹ ∫ f(τ) τ / (τ ^ 2 + 1 / 4) dτ`. -/
noncomputable def Lc (f : ℝ → ℂ) : ℂ := (Real.pi * Complex.I)⁻¹ * ∫ τ, f τ * wgt τ

variable {f g : ℝ → ℂ} {C D : ℝ}

end LittExact

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

/-- `1 / (1 / 2 - i τ + h)`. -/
noncomputable def mm (h τ : ℝ) : ℂ := (hp (-τ) + h)⁻¹

/-- `1 / ((1 / 2 + i τ) (1 / 2 - i τ + h))`. -/
noncomputable def k0 (h τ : ℝ) : ℂ := (hp τ)⁻¹ * mm h τ

/-- The integrals `(π i)⁻¹ ∫ k ^ i m ^ j exp (- y k) τ / (τ ^ 2 + 1 / 4) dτ`. -/
noncomputable def L1 (h y : ℝ) : ℂ := Lc fun τ => k0 h τ * Complex.exp (-(y * k0 h τ))

@[inherit_doc L1] noncomputable def L2 (h y : ℝ) : ℂ := Lc fun τ => k0 h τ * k0 h τ * Complex.exp (-(y * k0 h τ))

@[inherit_doc L1] noncomputable def R1 (h y : ℝ) : ℂ := Lc fun τ => k0 h τ * mm h τ * Complex.exp (-(y * k0 h τ))

@[inherit_doc L1] noncomputable def R2 (h y : ℝ) : ℂ := Lc fun τ => k0 h τ * k0 h τ * mm h τ * Complex.exp (-(y * k0 h τ))

variable {f g : ℝ → ℂ} {C D : ℝ}

end LittExact

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ}

/-- `1 / (q - 1)`. -/
noncomputable def Gq (q : ℕ) : ℝ := 1 / ((q:ℝ) - 1)

/-- `1 + 1 / q + … + 1 / q ^ j`. -/
noncomputable def En (q j : ℕ) : ℝ := ∑ s ∈ Finset.range (j + 1), ((q:ℝ)⁻¹) ^ s

variable {j : ℕ} {x : ℝ}

end LittExact

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l i : ℕ} {A B : ℕ → Fin q} {c : Fin q}

/-- The second term: `E` and `σ` depend on the class, `D` is the derivative of `G`. -/
noncomputable def V (E σ D m h y : ℝ) : ℂ :=
  (m * E + σ) * (L1 h y - y * L2 h y) - E * D * (R1 h y - y * R2 h y) - E * L1 h y + E * y / 2 * L2 h y

/-- `Σ s q ^ (-s)` for `0 < s < l`. -/
noncomputable def Dl (q l : ℕ) : ℝ := ∑ s ∈ Finset.range l, (s:ℝ) * ((q:ℝ)⁻¹) ^ s

/-- `Σ s q ^ (-s)` for `s ≤ i`. -/
noncomputable def sg1 (q i : ℕ) : ℝ := Dl q (i + 1)

end LittExact

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l i j : ℕ} {A B A' B' : ℕ → Fin q} {c c' : Fin q}

/-- `Σ s q ^ (-s)` over all `s`. -/
noncomputable def Di (q : ℕ) : ℝ := q * Gq q ^ 2

/-- The second term of the class `i` at the length `l = m`. -/
noncomputable def Wq (q i : ℕ) (m x : ℝ) : ℝ :=
  (V (En q i) (sg1 q i) (Di q) m (Gq q) (x * En q i) - q * Gq q * (x * En q i) * R1 (Gq q) (x * En q i)).re

/-- The coefficient of the length in the second term. -/
noncomputable def Pq (q i : ℕ) (x : ℝ) : ℝ := (En q i * (L1 (Gq q) (x * En q i) - (x * En q i : ℝ) * L2 (Gq q) (x * En q i))).re

end LittExact

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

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

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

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

end LittThreshold

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open Finset LittThreshold Filter Topology

namespace LittFixed

variable {q : ℕ} [NeZero q] {l : ℕ}

/-- The two words use all the letters. -/
def Covers (A B : Fin l → Fin q) : Prop := ∀ x : Fin q, (∃ i, A i = x) ∨ ∃ i, B i = x

/-- The pair is one of the most unfair ones at time `n` among those that use the whole alphabet. -/
def MostUnfairFull (n : ℕ) (A B : Fin l → Fin q) : Prop :=
  A ≠ B ∧ Covers A B ∧ ∀ A' B' : Fin l → Fin q, A' ≠ B' → Covers A' B' → |bias n A' B'| ≤ |bias n A B|

end LittFixed

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open Set Filter Topology

namespace LittExact

open LittThreshold LittFixed

/-- The place `x` of the crossing `j`: there `J` takes the same value at `(1 + 1/q + … + 1/q ^ j) x` and at `(1 + 1/q + … + 1/q ^ (j + 1)) x`. -/
def IsCrossing (q j : ℕ) (x : ℝ) : Prop := 0 < x ∧ J q (En q j * x) = J q (En q (j + 1) * x)

/-- The difference of the slopes at the crossing. -/
noncomputable def steep (q j : ℕ) (x : ℝ) : ℝ := En q j * deriv (J q) (En q j * x) - En q (j + 1) * deriv (J q) (En q (j + 1) * x)

/-- The coefficient of `l`. -/
noncomputable def coefA (q j : ℕ) (x : ℝ) : ℝ := (Pq q (j + 1) x - Pq q j x) / steep q j x

/-- The constant coefficient. -/
noncomputable def coefB (q j : ℕ) (x : ℝ) : ℝ := (Wq q (j + 1) 0 x - Wq q j 0 x) / steep q j x

/-- The exact place of the crossing for the words of length `l`. -/
noncomputable def place (q j : ℕ) (x : ℝ) (l : ℕ) : ℝ := x * q ^ l + coefA q j x * l + coefB q j x

variable {q l : ℕ}

/-- The first `l - j - 1` letters are `c`; the next one and the last one are not. -/
def Tail (j : ℕ) (A : Fin l → Fin q) (c : Fin q) : Prop :=
  j < l ∧ ∀ i : Fin l, (i.val + j + 1 < l → A i = c) ∧ (i.val + j + 1 = l ∨ i.val + 1 = l → A i ≠ c)

/-- The bets of the class `j`: `B = c ⋯ c` and `A`, read in one of the two directions, is `c ⋯ c` followed by `j + 1` letters, the first and the
last of them different from `c`. -/
def Class (j : ℕ) (A B : Fin l → Fin q) : Prop := ∃ c, (∀ i, B i = c) ∧ (Tail j A c ∨ Tail j (A ∘ Fin.rev) c)

/-- `A` has no border, and it does not begin or end with `c`; with two letters, it begins with one `c` only. -/
def Free (A : Fin l → Fin q) (c : Fin q) : Prop :=
  (∀ s, 0 < s → s < l → ∃ i : Fin l, ∃ h : i.val + s < l, A ⟨i.val + s, h⟩ ≠ A i) ∧
    ((∀ i : Fin l, i.val = 0 ∨ i.val + 1 = l → A i ≠ c) ∨ (q = 2 ∧ ∀ i : Fin l, (i.val = 0 → A i = c) ∧ (i.val = 1 → A i ≠ c)))

/-- The bets with the fewest overlaps. -/
def FreePair (A B : Fin l → Fin q) : Prop := ∃ c, (∀ i, B i = c) ∧ (Free A c ∨ Free (A ∘ Fin.rev) c)

/-- From `n` on, the most unfair bets that use the whole alphabet are the ones of the class `q - 2`, in any order, and no other. -/
def settledAll (q l n : ℕ) : Prop :=
  ∀ m, n ≤ m → ∀ A B : Fin l → Fin q, MostUnfairFull m A B ↔ Covers A B ∧ (Class (q - 2) A B ∨ Class (q - 2) B A)

/-- The first time from which they are settled. -/
noncomputable def nAll (q l : ℕ) : ℕ := sInf {n | settledAll q l n}

/-- **The crossings.** For each `j` there is one and only one crossing; they decrease to a positive limit. -/
theorem crossings (q : ℕ) (hq : 2 ≤ q) : ∃ x : ℕ → ℝ, (∀ j y, IsCrossing q j y ↔ y = x j) ∧ StrictAnti x ∧ ∃ t, 0 < t ∧ Tendsto x atTop (𝓝 t) := by
  sorry

/-- **The exact threshold.** The first time from which the most unfair bets are the conjectured ones is `x q ^ l + a l + b`, rounded up, with an
error that tends to zero before the rounding. -/
theorem exact_threshold (q : ℕ) (hq : 2 ≤ q) (x : ℝ) (hx : IsCrossing q 0 x) (η : ℝ) (hη : 0 < η) : ∀ᶠ l in atTop,
    (∃ n, settled q l n) ∧ place q 0 x l - η < n0 q l ∧ (n0 q l : ℝ) < place q 0 x l + η + 1 := by
  sorry

/-- **The exact threshold for the bets that use the whole alphabet.** -/
theorem exact_threshold_all (q : ℕ) (hq : 2 ≤ q) (x : ℝ) (hx : IsCrossing q (q - 2) x) (η : ℝ) (hη : 0 < η) : ∀ᶠ l in atTop,
    (∃ n, settledAll q l n) ∧ place q (q - 2) x l - η < nAll q l ∧ (nAll q l : ℝ) < place q (q - 2) x l + η + 1 := by
  sorry

/-- **The most unfair bets between two crossings** are the ones of one class. -/
theorem between_crossings (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (x y : ℝ) (hx : IsCrossing q j x) (hy : IsCrossing q (j + 1) y) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ l in atTop, ∀ n : ℕ, place q (j + 1) y l + η ≤ n → n ≤ place q j x l - η →
      ∀ A B : Fin l → Fin q, MostUnfair n A B ↔ Class (j + 1) A B ∨ Class (j + 1) B A := by
  sorry

/-- **The most unfair bets before all the crossings** are the ones with the fewest overlaps. -/
theorem before_crossings (q : ℕ) (hq : 2 ≤ q) (α β γ : ℝ) (hα : 0 < α) (hβ : β < γ) (hγ : ∀ j x, IsCrossing q j x → γ ≤ x) :
    ∀ᶠ l in atTop, ∀ n : ℕ, α * q ^ l ≤ n → n ≤ β * q ^ l →
      ∀ A B : Fin l → Fin q, MostUnfair n A B ↔ FreePair A B ∨ FreePair B A := by
  sorry

end LittExact

end
