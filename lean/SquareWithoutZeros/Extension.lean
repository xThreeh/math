import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Option

/-! # Binary matrices whose square has no zero entry -/

namespace SquareWithoutZeros

open Finset

/-- Every ordered pair is joined by a walk of length two. -/
def Good {V : Type*} (M : V → V → Prop) : Prop := ∀ i j, ∃ k, M i k ∧ M k j

/-- The square of a matrix of zeros and ones has no zero entry exactly when its relation is `Good`. -/
theorem square_ne_zero {V : Type*} [Fintype V] (M : V → V → Prop) [∀ i j, Decidable (M i j)] :
    (∀ i j, ((Matrix.of fun i j => if M i j then (1 : ℕ) else 0) *
      (Matrix.of fun i j => if M i j then (1 : ℕ) else 0)) i j ≠ 0) ↔ Good M := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp [Matrix.mul_apply, Finset.sum_eq_zero_iff, and_comm]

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
  simp only [Good, Option.forall, Option.exists, extend]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun i j hn => (h3 i).2 j |>.resolve_right hn, fun i => ?_, fun j => ?_, ?_⟩
    · rcases (h3 i).1 with h | h
      · exact Or.inr h.symm
      · exact Or.inl h
    · rcases h2 j with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rcases h1 with h | h
      · exact Or.inr h.1
      · exact Or.inl h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨?_, fun j => ?_⟩, fun i => ⟨?_, fun j => ?_⟩⟩
    · rcases h4 with h | h
      · exact Or.inr h
      · exact Or.inl ⟨h, h⟩
    · rcases h3 j with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rcases h2 i with h | h
      · exact Or.inr h
      · exact Or.inl h.symm
    · by_cases h : ∃ k, A i k ∧ A k j
      · exact Or.inr h
      · exact Or.inl (h1 i j h)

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

theorem good_iff [Fintype V] (A : V → V → Prop) (c r : Finset V) (l : Prop) :
    Good (extend A c r l) ↔ c ∈ C A l ∧ r ∈ R A l ∧ (¬ Disjoint r c ∨ l) := by
  rw [good_extend]
  simp only [C, R, mem_filter, mem_univ, true_and, mem_coe, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨fun i j h => (h1 i j h).1, h2⟩, ⟨fun i j h => (h1 i j h).2, h3⟩, h4⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h1', h3⟩, h4⟩
    exact ⟨fun i j h => ⟨h1 i j h, h1' i j h⟩, h2, h3, h4⟩

open Classical in
/-- The number of extensions of `A`. -/
theorem card_extensions [Fintype V] (A : V → V → Prop) :
    (univ.filter fun x : (Finset V × Finset V) × Bool =>
        Good (extend A x.1.1 x.1.2 (x.2 = true))).card =
      (C A True).card * (R A True).card + ((C A False).card * (R A False).card -
        ∑ c ∈ C A False, ((R A False).filter fun r => Disjoint r c).card) := by
  have e : (univ.filter fun x : (Finset V × Finset V) × Bool =>
      Good (extend A x.1.1 x.1.2 (x.2 = true))) =
      (C A True ×ˢ R A True).image (fun x => (x, true)) ∪
      ((C A False ×ˢ R A False).filter fun x => ¬ Disjoint x.2 x.1).image (fun x => (x, false)) := by
    ext ⟨⟨c, r⟩, l⟩
    cases l <;> simp [good_iff, and_assoc]
  have d : (((C A False ×ˢ R A False).filter fun x => Disjoint x.2 x.1)).card =
      ∑ c ∈ C A False, ((R A False).filter fun r => Disjoint r c).card := by
    rw [card_filter, sum_product]
    simp only [card_filter]
  have s := card_filter_add_card_filter_not (s := C A False ×ˢ R A False)
    (fun x => Disjoint x.2 x.1)
  rw [e, card_union_of_disjoint, card_image_of_injective _ (Prod.mk_left_injective _),
    card_image_of_injective _ (Prod.mk_left_injective _), card_product, ← d]
  · rw [card_product] at s
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨x, l⟩ h1 h2
    simp only [mem_image, Prod.mk.injEq] at h1 h2
    obtain ⟨_, _, _, rfl⟩ := h1
    obtain ⟨_, _, _, h⟩ := h2
    exact absurd h (by simp)

/-- A relation on `Option V` is a relation on `V` with the two sets and the loop of the new vertex. -/
noncomputable def split [Fintype V] :
    (Option V → Option V → Prop) ≃ (V → V → Prop) × ((Finset V × Finset V) × Bool) := by
  classical
  exact {
    toFun := fun M => (fun i j => M (some i) (some j),
      ((univ.filter fun i => M (some i) none, univ.filter fun j => M none (some j)),
        decide (M none none)))
    invFun := fun x => extend x.1 x.2.1.1 x.2.1.2 (x.2.2 = true)
    left_inv := fun M => by
      funext i j
      cases i <;> cases j <;> simp [extend]
    right_inv := fun ⟨A, ⟨c, r⟩, l⟩ => by cases l <;> simp [extend] }

open Classical in
/-- The sum that gives `a(n)` from the matrices of order `n - 1`. -/
theorem card_good [Fintype V] :
    (univ.filter fun M : Option V → Option V → Prop => Good M).card =
      ∑ A : V → V → Prop, ((C A True).card * (R A True).card +
        ((C A False).card * (R A False).card -
          ∑ c ∈ C A False, ((R A False).filter fun r => Disjoint r c).card)) := by
  simp_rw [← card_extensions]
  have h : (univ.filter fun M : Option V → Option V → Prop => Good M).card =
      (univ.filter fun x : (V → V → Prop) × ((Finset V × Finset V) × Bool) =>
        Good (extend x.1 x.2.1.1 x.2.1.2 (x.2.2 = true))).card := by
    refine card_equiv split fun M => ?_
    have := split.symm_apply_apply M
    change extend (split M).1 (split M).2.1.1 (split M).2.1.2 ((split M).2.2 = true) = M at this
    simp only [mem_filter, mem_univ, true_and, this]
  rw [h, card_filter, ← univ_product_univ, sum_product]
  simp only [card_filter]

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
  classical
  let _ : ∀ σ : alternatingGroup V, Fintype (MulAction.fixedBy {M : V → V → Prop // Good M} σ) :=
    fun σ => Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel (alternatingGroup V)
    {M : V → V → Prop // Good M})) := Fintype.ofFinite _
  simp_rw [Nat.card_eq_fintype_card]
  rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, ← card_alternatingGroup]
  exact dvd_mul_left _ _

end SquareWithoutZeros
