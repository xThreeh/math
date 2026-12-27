import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

section

namespace IsingLeafMonotonicity

open scoped BigOperators

abbrev Config (V : Type*) := V → Bool

def spin (b : Bool) : ℝ := if b then 1 else -1

def upd {V : Type*} [DecidableEq V] (σ : Config V) (x : V) (b : Bool) : Config V :=
  Function.update σ x b

def flip {V : Type*} [DecidableEq V] (σ : Config V) (x : V) : Config V :=
  upd σ x (!σ x)

section Model

variable {V : Type*} [DecidableEq V]

noncomputable def J_with (J : V → V → ℝ) (u v : V) (J₁ : ℝ) : V → V → ℝ :=
  fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then J₁ else J x y

variable [Fintype V]

noncomputable def hamiltonian (J : V → V → ℝ) (h : V → ℝ) (σ : Config V) : ℝ :=
  (∑ x : V, h x * spin (σ x)) +
    (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, J x y * spin (σ x) * spin (σ y)

noncomputable def localField (J : V → V → ℝ) (h : V → ℝ) (σ : Config V) (x : V) : ℝ :=
  h x + ∑ y : V, J x y * spin (σ y)

noncomputable def gibbsWeight (J : V → V → ℝ) (h : V → ℝ) (σ : Config V) : ℝ :=
  Real.exp (hamiltonian J h σ)

noncomputable def Z (J : V → V → ℝ) (h : V → ℝ) : ℝ :=
  ∑ σ : Config V, gibbsWeight J h σ

noncomputable def gibbsProb (J : V → V → ℝ) (h : V → ℝ) (σ : Config V) : ℝ :=
  gibbsWeight J h σ / Z J h

noncomputable def expect (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) : ℝ :=
  ∑ σ : Config V, gibbsProb J h σ * f σ

noncomputable def variance (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) : ℝ :=
  ∑ σ : Config V, gibbsProb J h σ * (f σ - expect J h f) ^ 2

noncomputable def pPlus (t : ℝ) : ℝ := Real.exp t / (2 * Real.cosh t)

noncomputable def pMinus (t : ℝ) : ℝ := Real.exp (-t) / (2 * Real.cosh t)

noncomputable def flipRate (J : V → V → ℝ) (h : V → ℝ) (x : V) (σ : Config V) : ℝ :=
  if σ x then pMinus (localField J h σ x) else pPlus (localField J h σ x)

noncomputable def dirichletSite (J : V → V → ℝ) (h : V → ℝ) (x : V) (f : Config V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : Config V, gibbsProb J h σ * flipRate J h x σ * (f σ - f (flip σ x)) ^ 2

noncomputable def dirichletForm (J : V → V → ℝ) (h : V → ℝ) (f : Config V → ℝ) : ℝ :=
  ∑ x : V, dirichletSite J h x f

end Model

end IsingLeafMonotonicity

end

section

namespace IsingLeafMonotonicity

open scoped BigOperators

section SpectralGap

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Continuous-time heat-bath Glauber spectral gap (Rayleigh-quotient infimum). -/
noncomputable def spectralGap (J : V → V → ℝ) (h : V → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ f : Config V → ℝ, variance J h f = 1 ∧ dirichletForm J h f = r }

/-- **Main theorem.**
For any finite simple graph on vertex set `V` with ferromagnetic couplings `J ≥ 0` (symmetric,
zero diagonal), any pendant leaf `v` attached only to `u ≠ v`, and any external field `h`
vanishing at the leaf (`h v = 0`), the continuous-time heat-bath Glauber spectral gap is
monotone non-increasing in the leaf edge coupling `J_{uv} ≥ 0`. -/
theorem spectralGap_antitone_leaf
    (J : V → V → ℝ) (h : V → ℝ) (u v : V)
    (hsym : ∀ x y, J x y = J y x)
    (hdiag : ∀ x, J x x = 0)
    (hferro : ∀ x y, 0 ≤ J x y)
    (huv : u ≠ v)
    (hleaf : ∀ w, w ≠ u → J v w = 0)
    (hhv : h v = 0)
    {J₁ J₂ : ℝ} (hJ₁ : 0 ≤ J₁) (hle : J₁ ≤ J₂) :
    spectralGap (J_with J u v J₂) h ≤ spectralGap (J_with J u v J₁) h := by
  sorry

/-- Heterogeneous star coupling matrix on `Fin (k + 1)` with hub `0` and leaves `1, ..., k`. -/
def starCoupling {k : ℕ} (w : Fin k → ℝ) (x y : Fin (k + 1)) : ℝ :=
  if hx : x = 0 then
    if hy : y = 0 then 0 else w (y.pred hy)
  else
    if y = 0 then w (x.pred hx) else 0

/-- **Corollary (All Heterogeneous Ferromagnetic Stars `K_{1,k}`):**
For any `k ≥ 1`, any nonnegative leaf couplings `w : Fin k → ℝ`, any external field `h`
vanishing on leaf `i.succ`, increasing the coupling on leaf edge `(0, i.succ)` from `J₁ ≥ 0`
to `J₂ ≥ J₁` cannot increase the continuous-time heat-bath Glauber spectral gap. -/
theorem spectralGap_star_antitone {k : ℕ} (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j)
    (h : Fin (k + 1) → ℝ) (i : Fin k) (hhi : h i.succ = 0)
    {J₁ J₂ : ℝ} (hJ₁ : 0 ≤ J₁) (hle : J₁ ≤ J₂) :
    spectralGap (J_with (starCoupling w) 0 i.succ J₂) h ≤
      spectralGap (J_with (starCoupling w) 0 i.succ J₁) h := by
  sorry

end SpectralGap

end IsingLeafMonotonicity

end
