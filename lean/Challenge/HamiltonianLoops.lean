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
  refine ⟨Fin.revPerm.trans p, fun i j hij => (h j.rev i.rev ?_).symm, fun i hi => hv i.rev ?_,
    fun i hi => hu i.rev ?_⟩ <;> rw [Fin.val_rev] <;> try rw [Fin.val_rev]
  all_goals omega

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

section

variable {V : Type*} [Fintype V]

/-- The number of Hamiltonian simple graphs on `n` labeled vertices for `2 ≤ n ≤ 11`, as published in the sequence
A326208 of the OEIS (Wiseman 2019; the values for `7 ≤ n ≤ 11` were contributed by Hüffner). -/
def published : ℕ → ℕ
  | 2 => 0
  | 3 => 1
  | 4 => 10
  | 5 => 218
  | 6 => 10078
  | 7 => 896756
  | 8 => 151676112
  | 9 => 47754337568
  | 10 => 28229412456056
  | 11 => 31665593711174080
  | _ => 0

/-- The column `H(n)` of the table. -/
def tableH : ℕ → ℕ
  | 2 => 0
  | 3 => 8
  | 4 => 160
  | 5 => 6976
  | 6 => 644992
  | 7 => 114784768
  | 8 => 38829084672
  | 9 => 24450220834816
  | 10 => 28906918355001344
  | 11 => 64851135920484515840
  | _ => 0

/-- The column `N(n)` of the table. -/
def tableN : ℕ → ℕ
  | 2 => 8
  | 3 => 56
  | 4 => 864
  | 5 => 25792
  | 6 => 1452160
  | 7 => 153650688
  | 8 => 29890392064
  | 9 => 10734151254016
  | 10 => 7121878663962624
  | 11 => 8935840374353690624
  | _ => 0

open Classical in
/-- The table for `2 ≤ n ≤ 11`: if the number of Hamiltonian simple graphs is the published one, the numbers of
Hamiltonian and non-Hamiltonian graphs with loops are those of the table. -/
theorem table (h2 : 2 ≤ Fintype.card V) (h11 : Fintype.card V ≤ 11)
    (hh : Fintype.card {G : SimpleGraph V // Hamiltonian G.Adj} = published (Fintype.card V)) :
    Fintype.card {M : {M : V → V → Prop // ∀ i j, M i j → M j i} // Hamiltonian M.1} = tableH (Fintype.card V) ∧
    Fintype.card {M : {M : V → V → Prop // ∀ i j, M i j → M j i} // ¬ Hamiltonian M.1} =
      tableN (Fintype.card V) := by
  sorry

end

end HamiltonianLoops
