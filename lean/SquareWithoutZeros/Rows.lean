import SquareWithoutZeros.Extension
import Mathlib.Logic.Equiv.Fintype

/-! # Counting by rows -/

namespace SquareWithoutZeros

open Finset

variable {V : Type*}

/-- The three conditions on the rows, where `z` is the last vertex. -/
theorem good_rows (M : V → V → Prop) (z : V) :
    Good M ↔
      (∀ i, i ≠ z → ¬ M i z → ∀ j, ∃ k, M i k ∧ M k j) ∧
      (∀ i, i ≠ z → M i z → ∀ j, (¬ ∃ k, k ≠ z ∧ M i k ∧ M k j) → M z j) ∧
      (∀ j, (∃ k, k ≠ z ∧ M z k ∧ M k j) ∨ (M z z ∧ M z j)) := by
  constructor
  · intro h
    refine ⟨fun i _ _ j => h i j, fun i _ _ j hn => ?_, fun j => ?_⟩
    · obtain ⟨k, h1, h2⟩ := h i j
      by_cases hk : k = z
      · exact hk ▸ h2
      · exact absurd ⟨k, hk, h1, h2⟩ hn
    · obtain ⟨k, h1, h2⟩ := h z j
      by_cases hk : k = z
      · subst hk
        exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨k, hk, h1, h2⟩
  · rintro ⟨h1, h2, h3⟩ i j
    by_cases hi : i = z
    · subst hi
      rcases h3 j with ⟨k, _, h⟩ | h
      · exact ⟨k, h⟩
      · exact ⟨i, h⟩
    · by_cases hz : M i z
      · by_cases hk : ∃ k, k ≠ z ∧ M i k ∧ M k j
        · obtain ⟨k, _, h⟩ := hk
          exact ⟨k, h⟩
        · exact ⟨z, hz, h2 i hi hz j hk⟩
      · exact h1 i hi hz j

/-- The condition on the first rows, which does not depend on the last one. -/
def FirstRows (A : V → Option V → Prop) : Prop :=
  ∀ i, ¬ A i none → ∀ j, ∃ k, A i (some k) ∧ A k j

/-- The two conditions on the last row. -/
def LastRow (A : V → Option V → Prop) (b : Option V → Prop) : Prop :=
  (∀ i, A i none → ∀ j, (¬ ∃ k, A i (some k) ∧ A k j) → b j) ∧
    ∀ j, (∃ k, b (some k) ∧ A k j) ∨ (b none ∧ b j)

/-- The rows of a matrix are the last one and the others. -/
def rows : (Option V → Option V → Prop) ≃ (V → Option V → Prop) × (Option V → Prop) where
  toFun M := (fun i => M (some i), M none)
  invFun x i := i.elim x.2 x.1
  left_inv M := by
    funext i
    cases i <;> rfl
  right_inv _ := rfl

theorem good_iff_rows (M : Option V → Option V → Prop) :
    Good M ↔ FirstRows (rows M).1 ∧ LastRow (rows M).1 (rows M).2 := by
  have h1 : ∀ p : Option V → Prop, (∀ i, i ≠ none → p i) ↔ ∀ i, p (some i) := fun p => by
    simp [Option.forall]
  have h2 : ∀ p : Option V → Prop, (∃ k, k ≠ none ∧ p k) ↔ ∃ k, p (some k) := fun p => by
    simp [Option.exists]
  rw [good_rows M none]
  simp only [h1, h2]
  refine and_congr (forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j => ?_) Iff.rfl
  rw [Option.exists]
  exact or_iff_right fun h => hi h.1

open Classical in
/-- The sum that gives `a(n)` from the choices of the first `n - 1` rows. -/
theorem card_rows [Fintype V] :
    (univ.filter fun M : Option V → Option V → Prop => Good M).card =
      ∑ A ∈ univ.filter fun A : V → Option V → Prop => FirstRows A,
        (univ.filter fun b => LastRow A b).card := by
  have h : (univ.filter fun M : Option V → Option V → Prop => Good M).card =
      (univ.filter fun x : (V → Option V → Prop) × (Option V → Prop) =>
        FirstRows x.1 ∧ LastRow x.1 x.2).card :=
    card_equiv rows fun M => by simp only [mem_filter, mem_univ, true_and, good_iff_rows]
  rw [h, card_filter, ← univ_product_univ, sum_product, sum_filter]
  refine sum_congr rfl fun A _ => ?_
  by_cases hA : FirstRows A
  · simp only [hA, true_and, if_true, card_filter]
  · simp [hA]

/-- Two sets with the same size that agree on `v` are the same up to a renaming that fixes `v`. -/
theorem exists_rename [Fintype V] (v : V) (N N' : Finset V) (hv : v ∈ N ↔ v ∈ N')
    (hc : N.card = N'.card) : ∃ σ : Equiv.Perm V, σ v = v ∧ ∀ j, σ j ∈ N' ↔ j ∈ N := by
  classical
  let f : Finset V → V → Bool × Bool := fun S j => (decide (j = v), decide (j ∈ S))
  have key : ∀ (S : Finset V) (c : Bool × Bool), Fintype.card {j // f S j = c} =
      match c with
      | (true, true) => if v ∈ S then 1 else 0
      | (true, false) => if v ∈ S then 0 else 1
      | (false, true) => (S.erase v).card
      | (false, false) => ((insert v S)ᶜ).card := by
    intro S c
    rw [Fintype.card_subtype]
    rcases c with ⟨_ | _, _ | _⟩ <;> simp only [f, Prod.mk.injEq, decide_eq_true_eq,
      decide_eq_false_iff_not]
    · congr 1
      ext j
      simp
    · congr 1
      ext j
      simp
    · by_cases h : v ∈ S
      · rw [if_pos h, card_eq_zero]
        ext j
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and, not_not]
        rintro rfl
        exact h
      · rw [if_neg h, card_eq_one]
        refine ⟨v, ?_⟩
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        exact h
    · by_cases h : v ∈ S
      · rw [if_pos h, card_eq_one]
        refine ⟨v, ?_⟩
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        exact h
      · rw [if_neg h, card_eq_zero]
        ext j
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        rintro rfl
        exact h
  have he : ∀ c, Fintype.card {j // f N j = c} = Fintype.card {j // f N' j = c} := by
    intro c
    rw [key, key]
    rcases c with ⟨_ | _, _ | _⟩ <;> by_cases h : v ∈ N <;>
      simp [h, hv.mp, ← hv, card_compl, card_erase_of_mem, hc]
  let σ : Equiv.Perm V := Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (he c)
  have hσ : ∀ j, f N' (σ j) = f N j := fun j => Equiv.ofFiberEquiv_map _ j
  refine ⟨σ, ?_, fun j => ?_⟩
  · simpa [f] using congrArg Prod.fst (hσ v)
  · simpa [f] using congrArg Prod.snd (hσ j)

open Classical in
/-- The number of matrices with a given row `v` depends only on the size of that row and on its loop. -/
theorem card_first_row [Fintype V] (v : V) (N N' : Finset V) (hv : v ∈ N ↔ v ∈ N')
    (hc : N.card = N'.card) :
    (univ.filter fun M : V → V → Prop => Good M ∧ ∀ j, M v j ↔ j ∈ N).card =
      (univ.filter fun M : V → V → Prop => Good M ∧ ∀ j, M v j ↔ j ∈ N').card := by
  obtain ⟨σ, h1, h2⟩ := exists_rename v N N' hv hc
  have hs : σ.symm v = v := by rw [Equiv.symm_apply_eq, h1]
  refine card_equiv (Equiv.arrowCongr σ (Equiv.arrowCongr σ (Equiv.refl Prop))) fun M => ?_
  simp only [mem_filter, mem_univ, true_and]
  change _ ↔ Good (fun i j => M (σ.symm i) (σ.symm j)) ∧ ∀ j, M (σ.symm v) (σ.symm j) ↔ j ∈ N'
  refine and_congr ⟨fun h i j => ?_, fun h i j => ?_⟩ ?_
  · obtain ⟨k, hk⟩ := h (σ.symm i) (σ.symm j)
    exact ⟨σ k, by simpa using hk⟩
  · obtain ⟨k, hk⟩ := h (σ i) (σ j)
    exact ⟨σ.symm k, by simpa using hk⟩
  · rw [hs]
    refine ⟨fun h j => ?_, fun h j => ?_⟩
    · rw [h, ← h2, Equiv.apply_symm_apply]
    · have := h (σ j)
      rwa [Equiv.symm_apply_apply, h2] at this

end SquareWithoutZeros
