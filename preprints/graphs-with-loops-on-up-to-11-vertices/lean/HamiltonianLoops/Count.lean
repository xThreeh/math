import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset

/-! # Hamiltonian graphs with loops -/

namespace HamiltonianLoops

open Finset

variable {V : Type*} [Fintype V]

/-- A Hamiltonian cycle of a graph with loops allowed: a cyclic order of all the vertices in which consecutive
vertices are joined and no edge is used twice. -/
def Hamiltonian (M : V → V → Prop) : Prop :=
  ∃ f : ZMod (Fintype.card V) ≃ V, (∀ i, M (f i) (f (i + 1))) ∧
    Function.Injective fun i => s(f i, f (i + 1))

/-- With at least two vertices only the edges between different vertices matter. -/
theorem hamiltonian_congr (h : 2 ≤ Fintype.card V) {M N : V → V → Prop}
    (hMN : ∀ i j, i ≠ j → (M i j ↔ N i j)) : Hamiltonian M ↔ Hamiltonian N := by
  have : Fact (1 < Fintype.card V) := ⟨h⟩
  refine exists_congr fun f => and_congr_left fun _ => forall_congr' fun i => hMN _ _ ?_
  intro e
  have := f.injective e
  simp at this

/-- A graph with loops is a simple graph and a set of vertices that carry a loop. -/
noncomputable def split : {M : V → V → Prop // ∀ i j, M i j → M j i} ≃ SimpleGraph V × Finset V := by
  classical
  exact {
    toFun := fun M => (⟨fun i j => i ≠ j ∧ M.1 i j, ⟨fun _ _ h => ⟨h.1.symm, M.2 _ _ h.2⟩⟩, ⟨fun _ h => h.1 rfl⟩⟩,
      univ.filter fun i => M.1 i i)
    invFun := fun x => ⟨fun i j => x.1.Adj i j ∨ (i = j ∧ i ∈ x.2), by
      rintro i j (h | ⟨rfl, h⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨rfl, h⟩⟩
    left_inv := fun M => by
      apply Subtype.ext; funext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    right_inv := fun ⟨G, s⟩ => by
      ext i j
      · simp only [ne_eq]
        constructor
        · rintro ⟨h, h' | h'⟩
          · exact h'
          · exact absurd h'.1 h
        · exact fun h => ⟨h.ne, Or.inl h⟩
      · simp }

theorem hamiltonian_split (h : 2 ≤ Fintype.card V) (M : {M : V → V → Prop // ∀ i j, M i j → M j i}) :
    Hamiltonian M.1 ↔ Hamiltonian (split M).1.Adj :=
  hamiltonian_congr h fun i j hij => by simp [split, hij]

open Classical in
/-- `H(n) = 2 ^ n h(n)`. -/
theorem card_hamiltonian (h : 2 ≤ Fintype.card V) :
    Fintype.card {M : {M : V → V → Prop // ∀ i j, M i j → M j i} // Hamiltonian M.1} =
      2 ^ Fintype.card V * Fintype.card {G : SimpleGraph V // Hamiltonian G.Adj} := by
  have e : {M : {M : V → V → Prop // ∀ i j, M i j → M j i} // Hamiltonian M.1} ≃
      {G : SimpleGraph V // Hamiltonian G.Adj} × Finset V :=
    (split.subtypeEquiv (q := fun x => Hamiltonian x.1.Adj) (hamiltonian_split h)).trans
      { toFun := fun x => (⟨x.1.1, x.2⟩, x.1.2), invFun := fun x => ⟨(x.1.1, x.2), x.1.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_finset, Nat.mul_comm]

open Classical in
/-- There are `2 ^ C(n, 2)` simple graphs on `n` labeled vertices. -/
theorem card_simple : Fintype.card (SimpleGraph V) = 2 ^ (Fintype.card V).choose 2 := by
  rw [← SimpleGraph.card_edgeFinset_top_eq_card_choose_two, ← card_powerset, ← Finset.card_univ]
  refine card_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_
  · intro G _
    rw [mem_powerset]
    exact SimpleGraph.edgeFinset_mono le_top
  · intro G _ H _ e
    exact SimpleGraph.edgeFinset_inj.1 e
  · intro s hs
    rw [mem_powerset] at hs
    refine ⟨SimpleGraph.fromEdgeSet s, mem_univ _, ?_⟩
    ext e
    have := @hs e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      mem_coe] at this ⊢
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    exact SimpleGraph.not_isDiag_of_mem_edgeSet _ (this h)

open Classical in
/-- `N(n) = 2 ^ n (2 ^ C(n, 2) - h(n))`. -/
theorem card_not_hamiltonian (h : 2 ≤ Fintype.card V) :
    Fintype.card {M : {M : V → V → Prop // ∀ i j, M i j → M j i} // ¬ Hamiltonian M.1} =
      2 ^ Fintype.card V * (2 ^ (Fintype.card V).choose 2 -
        Fintype.card {G : SimpleGraph V // Hamiltonian G.Adj}) := by
  rw [Fintype.card_subtype_compl, card_hamiltonian h, Fintype.card_congr split, Fintype.card_prod,
    Fintype.card_finset, card_simple, Nat.mul_sub, Nat.mul_comm]

end HamiltonianLoops
