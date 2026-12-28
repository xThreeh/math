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
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Combinatorics.Colex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

section

attribute [-instance] NPow.toPow

namespace ZeilbergerUnfairBet

def hasShiftAux {l q : Nat} (u v : Fin l → Fin q) (s : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    hasShiftAux u v s i &&
      if h1 : s + i < l then
        if h2 : i < l then
          decide (u ⟨s + i, h1⟩ = v ⟨i, h2⟩)
        else true
      else true

def hasShift {l q : Nat} (u v : Fin l → Fin q) (s : Nat) : Bool :=
  if 1 ≤ s && s < l then hasShiftAux u v s (l - s) else false

/-- Integer correlation sum `∑_{s=1}^{n} 1[hasShift u v s] · q^{l-s}`. -/
def corrAux (q l : Nat) (u v : Fin l → Fin q) : Nat → Nat
  | 0 => 0
  | s + 1 => corrAux q l u v s + if hasShift u v (s + 1) then q ^ (l - (s + 1)) else 0

def corr (q l : Nat) (u v : Fin l → Fin q) : Nat :=
  corrAux q l u v (l - 1)

/-- Scaled variance denominator `q^l + corr A A + corr B B - corr A B - corr B A`. -/
def denomInt (q l : Nat) (A B : Fin l → Fin q) : Int :=
  (q ^ l : Int) + corr q l A A + corr q l B B - corr q l A B - corr q l B A

/-- Predicate: word `B` is constant. -/
def isConst {l q : Nat} (B : Fin l → Fin q) : Prop :=
  ∀ i j : Fin l, B i = B j

/-- Full-alphabet extremal pairs for `q ≥ 2`, `l ≥ q`:
    `B = c^l`, `A` uses every letter `x ≠ c`, `corr A A = 0`, and either the first
    `l - q + 1` positions or the last `l - q + 1` positions of `A` equal `c`. -/
def isFullAlphabetExtremal (l q : Nat) (_hq : 2 ≤ q) (_hlq : q ≤ l) (A B : Fin l → Fin q) : Prop :=
  ∃ c : Fin q,
    (∀ i : Fin l, B i = c) ∧
    (∀ x : Fin q, x ≠ c → ∃ i : Fin l, A i = x) ∧
    corr q l A A = 0 ∧
    ((∀ i : Fin l, i.val < l - q + 1 → A i = c) ∨
     (∀ i : Fin l, q - 1 ≤ i.val → A i = c))

/-- `B` repeats a block of `q - l` different letters, and `A` has `l` different letters that are not in `B`. -/
def isBlockPair {l q : Nat} (A B : Fin l → Fin q) : Prop :=
  (∀ i j : Fin l, B i = B j ↔ i.val % (q - l) = j.val % (q - l)) ∧
  (∀ i j : Fin l, A i = A j → i = j) ∧ (∀ i j : Fin l, A i ≠ B j)

end ZeilbergerUnfairBet

end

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

variable {q : ℕ} [NeZero q]

end LittThreshold

end

section

open Finset LittThreshold ZeilbergerUnfairBet Filter Topology

namespace LittFixed

variable {q : ℕ} [NeZero q] {l : ℕ}

/-- **The formula of Janson, Nica and Segert**, for two different words of the same length. -/
theorem asymptotic (hq : 2 ≤ q) (hl : 0 < l) {A B : Fin l → Fin q} (hAB : A ≠ B) :
    Tendsto (fun n : ℕ => Real.sqrt n * bias n A B) atTop
      (𝓝 (((corr q l B B : ℝ) - corr q l A A) / (2 * Real.sqrt (Real.pi * denomInt q l A B)))) := by
  sorry

/-- **The conjecture of Ekhad and Zeilberger**, for every length `l ≥ 2` and every alphabet of `q ≥ 2` letters: from some
number of letters on, the most unfair bets are `c ⋯ c` against `d c ⋯ c` or `c ⋯ c d`, in any order, and no other. -/
theorem ekhad_zeilberger (q l : ℕ) (hq : 2 ≤ q) (hl : 2 ≤ l) : ∃ n, settled q l n := by
  sorry

end LittFixed

end

section

open Finset LittThreshold ZeilbergerUnfairBet Filter Topology

namespace LittFixed

variable {q : ℕ} [NeZero q] {l : ℕ}

/-- The two words use all the letters. -/
def Covers (A B : Fin l → Fin q) : Prop := ∀ x : Fin q, (∃ i, A i = x) ∨ ∃ i, B i = x

/-- The pair is one of the most unfair ones at time `n` among those that use the whole alphabet. -/
def MostUnfairFull (n : ℕ) (A B : Fin l → Fin q) : Prop :=
  A ≠ B ∧ Covers A B ∧ ∀ A' B' : Fin l → Fin q, A' ≠ B' → Covers A' B' → |bias n A' B'| ≤ |bias n A B|

/-- **The version with the whole alphabet**, when it has at most `l` letters. -/
theorem full_alphabet (q l : ℕ) (hq : 2 ≤ q) (hlq : q ≤ l) :
    ∃ n, ∀ m, n ≤ m → ∀ A B : Fin l → Fin q, MostUnfairFull m A B ↔ isFullAlphabetExtremal l q hq hlq A B ∨ isFullAlphabetExtremal l q hq hlq B A := by
  sorry

/-- The version with the whole alphabet, when it has `l + 1` letters: a constant word against the other letters, in any order. -/
theorem full_alphabet_succ (l : ℕ) (hl : 2 ≤ l) :
    ∃ n, ∀ m, n ≤ m → ∀ A B : Fin l → Fin (l + 1), MostUnfairFull m A B ↔ Covers A B ∧ (isConst A ∨ isConst B) := by
  sorry

/-- The version with the whole alphabet, when it has between `l + 2` and `2 l - 1` letters: the pairs of `isBlockPair`. -/
theorem full_alphabet_large (q l : ℕ) (h1 : l + 2 ≤ q) (h2 : q < 2 * l) :
    ∃ n, ∀ m, n ≤ m → ∀ A B : Fin l → Fin q, MostUnfairFull m A B ↔ Covers A B ∧ (isBlockPair A B ∨ isBlockPair B A) := by
  sorry

/-- With `2 l` letters or more, every bet that uses the whole alphabet is fair, for every number of letters `n`. -/
theorem full_alphabet_fair (q l : ℕ) (hl : 2 ≤ l) (hq : 2 * l ≤ q) (A B : Fin l → Fin q) (hc : Covers A B) (n : ℕ) : bias n A B = 0 := by
  sorry

end LittFixed

end
