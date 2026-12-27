import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

namespace HamiltonianLoops

open Finset

section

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

end

section

variable {V : Type*} [Fintype V]

/-- Some Hamiltonian path of `G` goes from `u` to `v`: an order of all the vertices that starts at `u` and ends at `v`,
in which consecutive vertices are adjacent. -/
def Joined (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ p : Fin (Fintype.card V) ≃ V, (∀ i j : Fin (Fintype.card V), (j : ℕ) = i + 1 → G.Adj (p i) (p j)) ∧
    (∀ i : Fin (Fintype.card V), (i : ℕ) = 0 → p i = u) ∧ ∀ i : Fin (Fintype.card V), (i : ℕ) + 1 = Fintype.card V → p i = v

theorem Joined.symm {G : SimpleGraph V} {u v : V} : Joined G u v → Joined G v u := by
  rintro ⟨p, h, hu, hv⟩
  refine ⟨Fin.revPerm.trans p, fun i j hij => ?_, fun i hi => hv _ ?_, fun i hi => hu _ ?_⟩
  · refine (h _ _ ?_).symm
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  · simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  · simp only [Fin.revPerm_apply, Fin.val_rev]
    omega

/-- The graph `E(G)`: two vertices are adjacent if and only if some Hamiltonian path of `G` joins them. -/
def E (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ Joined G u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- The number of independent sets of a graph, including the empty set. -/
noncomputable def independentSets (G : SimpleGraph V) : ℕ :=
  (univ.filter fun S : Finset V => G.IsIndepSet (S : Set V)).card

end

open Classical in
/-- The number of Hamiltonian simple graphs on `n` labeled vertices. -/
noncomputable def h (n : ℕ) : ℕ := Fintype.card {G : SimpleGraph (Fin n) // Hamiltonian G.Adj}

/-- The formula for `h(n)`: the sum is over the graphs `G` on `n - 1` labeled vertices. -/
theorem adding_a_vertex (n : ℕ) (hn : 3 ≤ n) :
    h n = ∑ G : SimpleGraph (Fin (n - 1)), (2 ^ (n - 1) - independentSets (E G)) := by
  sorry

end HamiltonianLoops
