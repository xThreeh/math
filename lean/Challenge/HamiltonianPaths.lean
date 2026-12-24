import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

namespace HamiltonianPaths

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `l` is a Hamiltonian path of the digraph induced on `X`. -/
def Path (D : V → V → Prop) (X : Finset V) (l : List V) : Prop :=
  l.Nodup ∧ (∀ v, v ∈ l ↔ v ∈ X) ∧ l.IsChain D

/-- The last vertices of the Hamiltonian paths of `D[X]`. -/
def E (D : V → V → Prop) (X : Finset V) : Set V := {u | ∃ l, Path D X l ∧ l.getLast? = some u}

/-- The first vertices of the Hamiltonian paths of `D[X]`. -/
def S (D : V → V → Prop) (X : Finset V) : Set V := {w | ∃ l, Path D X l ∧ l.head? = some w}

/-- The union of the sets `S (V \ X)` over the sets `X ≠ V` with `u ∈ E X`. -/
def T (D : V → V → Prop) (u : V) : Set V := {w | ∃ X, X ≠ univ ∧ u ∈ E D X ∧ w ∈ S D Xᶜ}

/-- The digraph with a new vertex `none`, its in-neighbors `I` and its out-neighbors `O`. -/
def extend (D : V → V → Prop) (I O : Finset V) : Option V → Option V → Prop
  | some u, some v => D u v
  | some u, none => u ∈ I
  | none, some w => w ∈ O
  | none, none => False

/-- The criterion for the extended digraph. -/
theorem no_path_iff [Nonempty V] (D : V → V → Prop) (I O : Finset V) :
    (¬ ∃ l, Path (extend D I O) univ l) ↔
      (∀ u ∈ I, u ∉ E D univ) ∧ ∀ w ∈ O, w ∉ S D univ ∧ ∀ u ∈ I, w ∉ T D u := by
  sorry

/-- For given `D` and `I`, the admissible sets `O` are those that avoid a set of `m` vertices, and there are
`2 ^ (|V| - m)` of them. -/
theorem card_avoid (U : Finset V) :
    (univ.filter fun O : Finset V => ∀ w ∈ O, w ∉ U).card = 2 ^ (Fintype.card V - U.card) := by
  sorry

open Classical in
/-- The digraphs without a Hamiltonian path are the complement of those that have one. A digraph without loops
is its set of arcs. -/
theorem card_no_path :
    (univ.filter fun A : Finset {x : V × V // x.1 ≠ x.2} =>
        ¬ ∃ l, Path (fun u v => ∃ h : u ≠ v, ⟨(u, v), h⟩ ∈ A) univ l).card =
      2 ^ (Fintype.card V * (Fintype.card V - 1)) -
        (univ.filter fun A : Finset {x : V × V // x.1 ≠ x.2} =>
          ∃ l, Path (fun u v => ∃ h : u ≠ v, ⟨(u, v), h⟩ ∈ A) univ l).card := by
  sorry

end HamiltonianPaths
