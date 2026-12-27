import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Option

namespace SquareWithoutZeros

open Finset

/-- Every ordered pair is joined by a walk of length two. -/
def Good {V : Type*} (M : V → V → Prop) : Prop := ∀ i j, ∃ k, M i k ∧ M k j

/-- The square of a matrix of zeros and ones has no zero entry exactly when its relation is `Good`. -/
theorem square_ne_zero {V : Type*} [Fintype V] (M : V → V → Prop) [∀ i j, Decidable (M i j)] :
    (∀ i j, ((Matrix.of fun i j => if M i j then (1 : ℕ) else 0) *
      (Matrix.of fun i j => if M i j then (1 : ℕ) else 0)) i j ≠ 0) ↔ Good M := by
  sorry

variable {V : Type*}

/-- The relation `A` with a new vertex `none`: `c` are its in-neighbours, `r` its out-neighbours and
`l` says whether it has a loop. -/
def extend (A : V → V → Prop) (c r : Set V) (l : Prop) : Option V → Option V → Prop
  | some i, some j => A i j
  | some i, none => i ∈ c
  | none, some j => j ∈ r
  | none, none => l

/-- The four conditions of the extension. -/
theorem good_extend (A : V → V → Prop) (c r : Set V) (l : Prop) :
    Good (extend A c r l) ↔
      (∀ i j, (¬ ∃ k, A i k ∧ A k j) → i ∈ c ∧ j ∈ r) ∧
      (∀ i, (∃ k, A i k ∧ k ∈ c) ∨ (l ∧ i ∈ c)) ∧
      (∀ j, (∃ k, k ∈ r ∧ A k j) ∨ (l ∧ j ∈ r)) ∧
      ((∃ k, k ∈ r ∧ k ∈ c) ∨ l) := by
  sorry

open Classical in
/-- The sets of in-neighbours that satisfy the conditions on columns. -/
noncomputable def C [Fintype V] (A : V → V → Prop) (l : Prop) : Finset (Finset V) :=
  univ.filter fun c => (∀ i j, (¬ ∃ k, A i k ∧ A k j) → i ∈ c) ∧
    ∀ i, (∃ k, A i k ∧ k ∈ c) ∨ (l ∧ i ∈ c)

open Classical in
/-- The sets of out-neighbours that satisfy the conditions on rows. -/
noncomputable def R [Fintype V] (A : V → V → Prop) (l : Prop) : Finset (Finset V) :=
  univ.filter fun r => (∀ i j, (¬ ∃ k, A i k ∧ A k j) → j ∈ r) ∧
    ∀ j, (∃ k, k ∈ r ∧ A k j) ∨ (l ∧ j ∈ r)

open Classical in
/-- The number of extensions of `A`. -/
theorem card_extensions [Fintype V] (A : V → V → Prop) :
    (univ.filter fun x : (Finset V × Finset V) × Bool =>
        Good (extend A x.1.1 x.1.2 (x.2 = true))).card =
      (C A True).card * (R A True).card + ((C A False).card * (R A False).card -
        ∑ c ∈ C A False, ((R A False).filter fun r => Disjoint r c).card) := by
  sorry

open Classical in
/-- The sum that gives `a(n)` from the matrices of order `n - 1`. -/
theorem card_good [Fintype V] :
    (univ.filter fun M : Option V → Option V → Prop => Good M).card =
      ∑ A : V → V → Prop, ((C A True).card * (R A True).card +
        ((C A False).card * (R A False).card -
          ∑ c ∈ C A False, ((R A False).filter fun r => Disjoint r c).card)) := by
  sorry

/-- Renaming the vertices. -/
instance rename : MulAction (Equiv.Perm V) {M : V → V → Prop // Good M} where
  smul σ M := ⟨fun i j => M.1 (σ⁻¹ i) (σ⁻¹ j), fun i j => by
    obtain ⟨k, h1, h2⟩ := M.2 (σ⁻¹ i) (σ⁻¹ j)
    exact ⟨σ k, by simpa using h1, by simpa using h2⟩⟩
  one_smul M := rfl
  mul_smul σ τ M := by
    apply Subtype.ext; funext i j
    change M.1 ((σ * τ)⁻¹ i) ((σ * τ)⁻¹ j) = M.1 (τ⁻¹ (σ⁻¹ i)) (τ⁻¹ (σ⁻¹ j))
    simp [mul_inv_rev]

/-- The numbers of matrices fixed by the even permutations add up to a multiple of `n! / 2`. -/
theorem symmetry [Fintype V] [DecidableEq V] [Nontrivial V] :
    (Fintype.card V).factorial / 2 ∣ ∑ σ : alternatingGroup V,
      Nat.card (MulAction.fixedBy {M : V → V → Prop // Good M} σ) := by
  sorry

/-- The three conditions on the rows, where `z` is the last vertex. -/
theorem good_rows (M : V → V → Prop) (z : V) :
    Good M ↔
      (∀ i, i ≠ z → ¬ M i z → ∀ j, ∃ k, M i k ∧ M k j) ∧
      (∀ i, i ≠ z → M i z → ∀ j, (¬ ∃ k, k ≠ z ∧ M i k ∧ M k j) → M z j) ∧
      (∀ j, (∃ k, k ≠ z ∧ M z k ∧ M k j) ∨ (M z z ∧ M z j)) := by
  sorry

/-- The condition on the first rows, which does not depend on the last one. -/
def FirstRows (A : V → Option V → Prop) : Prop :=
  ∀ i, ¬ A i none → ∀ j, ∃ k, A i (some k) ∧ A k j

/-- The two conditions on the last row. -/
def LastRow (A : V → Option V → Prop) (b : Option V → Prop) : Prop :=
  (∀ i, A i none → ∀ j, (¬ ∃ k, A i (some k) ∧ A k j) → b j) ∧
    ∀ j, (∃ k, b (some k) ∧ A k j) ∨ (b none ∧ b j)

open Classical in
/-- The sum that gives `a(n)` from the choices of the first `n - 1` rows. -/
theorem card_rows [Fintype V] :
    (univ.filter fun M : Option V → Option V → Prop => Good M).card =
      ∑ A ∈ univ.filter fun A : V → Option V → Prop => FirstRows A,
        (univ.filter fun b => LastRow A b).card := by
  sorry

open Classical in
/-- The number of matrices with a given row `v` depends only on the size of that row and on its loop. -/
theorem card_first_row [Fintype V] (v : V) (N N' : Finset V) (hv : v ∈ N ↔ v ∈ N')
    (hc : N.card = N'.card) :
    (univ.filter fun M : V → V → Prop => Good M ∧ ∀ j, M v j ↔ j ∈ N).card =
      (univ.filter fun M : V → V → Prop => Good M ∧ ∀ j, M v j ↔ j ∈ N').card := by
  sorry

end SquareWithoutZeros
