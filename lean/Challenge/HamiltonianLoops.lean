import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset

namespace HamiltonianLoops

open Finset

variable {V : Type*} [Fintype V]

/-- A Hamiltonian cycle of a graph with loops allowed: a cyclic order of all the vertices in which consecutive
vertices are joined and no edge is used twice. -/
def Hamiltonian (M : V → V → Prop) : Prop :=
  ∃ f : ZMod (Fintype.card V) ≃ V, (∀ i, M (f i) (f (i + 1))) ∧
    Function.Injective fun i => s(f i, f (i + 1))

open Classical in
/-- `H(n) = 2 ^ n h(n)`. -/
theorem card_hamiltonian (h : 2 ≤ Fintype.card V) :
    Fintype.card {M : {M : V → V → Prop // ∀ i j, M i j → M j i} // Hamiltonian M.1} =
      2 ^ Fintype.card V * Fintype.card {G : SimpleGraph V // Hamiltonian G.Adj} := by
  sorry

open Classical in
/-- There are `2 ^ C(n, 2)` simple graphs on `n` labeled vertices. -/
theorem card_simple : Fintype.card (SimpleGraph V) = 2 ^ (Fintype.card V).choose 2 := by
  sorry

open Classical in
/-- `N(n) = 2 ^ n (2 ^ C(n, 2) - h(n))`. -/
theorem card_not_hamiltonian (h : 2 ≤ Fintype.card V) :
    Fintype.card {M : {M : V → V → Prop // ∀ i j, M i j → M j i} // ¬ Hamiltonian M.1} =
      2 ^ Fintype.card V * (2 ^ (Fintype.card V).choose 2 -
        Fintype.card {G : SimpleGraph V // Hamiltonian G.Adj}) := by
  sorry

end HamiltonianLoops
