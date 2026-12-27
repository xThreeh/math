import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype

namespace OneTriangle

open Finset

/-- The number of triangles. -/
noncomputable def triangles {V : Type*} (G : SimpleGraph V) : ℕ := (G.cliqueSet 3).ncard

/-- No vertex is isolated. -/
def Covered {V : Type*} (G : SimpleGraph V) : Prop := ∀ v, ∃ w, G.Adj v w

open Classical in
/-- Graphs on `V` with `m` triangles. -/
noncomputable def a (m : ℕ) (V : Type*) [Fintype V] : ℕ :=
  (univ.filter fun G : SimpleGraph V => triangles G = m).card

open Classical in
/-- Graphs on `V` with `m` triangles and no isolated vertex. -/
noncomputable def c (m : ℕ) (V : Type*) [Fintype V] : ℕ :=
  (univ.filter fun G : SimpleGraph V => triangles G = m ∧ Covered G).card

/-- `a(n) = ∑ C(n, k) c(k)`, with `n` the number of vertices. -/
theorem binomial (m : ℕ) (V : Type*) [Fintype V] :
    a m V = ∑ k ∈ range (Fintype.card V + 1), (Fintype.card V).choose k * c m (Fin k) := by
  sorry

open Classical in
/-- The number of ordered triples of pairwise disjoint independent sets of `K`; the sets may be empty. -/
noncomputable def d {W : Type*} [Fintype W] (K : SimpleGraph W) : ℕ :=
  (univ.filter fun X : Fin 3 → Finset W =>
    (∀ i, K.IsIndepSet (X i : Set W)) ∧ Pairwise fun i j => Disjoint (X i) (X j)).card

/-- The formula for `a(n)`: the sum is over the graphs without triangles on `n - 3` labeled vertices. -/
theorem outside (n : ℕ) (hn : 3 ≤ n) [DecidablePred fun K : SimpleGraph (Fin (n - 3)) => K.CliqueFree 3] :
    a 1 (Fin n) = n.choose 3 * ∑ K : SimpleGraph (Fin (n - 3)) with K.CliqueFree 3, d K := by
  sorry

end OneTriangle
