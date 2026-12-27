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

/-- The number of graphs on `k` labeled vertices with exactly one triangle and no isolated vertex, for `k ≤ 14`, as
published in the sequence A372171 of the OEIS (Wiseman 2024; the values for `11 ≤ k ≤ 14` were contributed by
Jovovic in 2026). -/
def published : ℕ → ℕ
  | 3 => 1
  | 4 => 12
  | 5 => 220
  | 6 => 5460
  | 7 => 191975
  | 8 => 9596160
  | 9 => 683389812
  | 10 => 69270116040
  | 11 => 9971744070090
  | 12 => 2032431646485900
  | 13 => 584437846186489438
  | 14 => 236192495624151891552
  | _ => 0

/-- The table of the paper. -/
def table : ℕ → ℕ
  | 3 => 1
  | 4 => 16
  | 5 => 290
  | 6 => 6980
  | 7 => 235270
  | 8 => 11298056
  | 9 => 777154308
  | 10 => 76560083040
  | 11 => 10772951132625
  | 12 => 2156819656113100
  | 13 => 611657566194524564
  | 14 => 244563277202460008884
  | _ => 0

/-- The table for `n ≤ 14`: if the numbers of graphs with exactly one triangle and no isolated vertex on `k ≤ n`
vertices are the published ones, the number of graphs on `n` vertices with exactly one triangle is that of the table. -/
theorem values (n : ℕ) (hn : n ≤ 14) (hc : ∀ k ≤ n, c 1 (Fin k) = published k) : a 1 (Fin n) = table n := by
  sorry

end OneTriangle
