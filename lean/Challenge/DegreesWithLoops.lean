import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! ### The programs that count partitions -/

namespace PartitionLists

/-- The sum of a list. It is written out, and not `List.sum`, so that the same instances are used with and without
Mathlib. -/
def total : List Nat → Nat
  | [] => 0
  | x :: l => x + total l

/-- The sum of `f i` for `i < k`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumBelow f k + f k

/-- `cnt P acc m t` counts the partitions `r` of `m` with parts at most `t` such that `P` accepts `acc.reverse ++ r`.
The partitions are made one at a time and not kept. -/
def cnt (P : List Nat → Bool) (acc : List Nat) (m t : Nat) : Nat :=
  match m with
  | 0 => if P acc.reverse then 1 else 0
  | m + 1 => sumBelow (fun i => cnt P ((i + 1) :: acc) (m - i) (i + 1)) (min (m + 1) t)
termination_by m
decreasing_by omega

/-- The number of partitions of `m` that `P` accepts. -/
def count (P : List Nat → Bool) (m : Nat) : Nat := cnt P [] m m

/-- The inequality with index `k + 1` holds: the sum of the first `k + 1` parts is at most `(k + 1) (k + c)` plus the
sum of `min (d, k + 1)` over the other parts `d`. For `c = 0` these are the inequalities of Erdős and Gallai, and for
`c = 2` those of Cairns and Mendan for graphs with loops. -/
def ineq (c : Nat) (l : List Nat) (k : Nat) : Bool :=
  decide (total (l.take (k + 1)) ≤ (k + 1) * (k + c) + total ((l.drop (k + 1)).map (fun d => min d (k + 1))))

/-- All the inequalities with index `1, …, l.length`. -/
def ineqs (c : Nat) (l : List Nat) : Bool := (List.range l.length).all (ineq c l)

end PartitionLists


open Finset

namespace DegreesWithLoops

section Graphs

variable {V : Type*} [Fintype V]

open Classical in
/-- The degree of `v`. A loop is counted twice. -/
noncomputable def deg (A : V → V → Prop) (v : V) : ℕ :=
  (∑ y, if A v y then 1 else 0) + if A v v then 1 else 0

/-- A loop can be moved to a vertex of the same or larger degree. The degrees do not change. -/
theorem move_loop {A : V → V → Prop} (hA : ∀ x y, A x y → A y x) {u v : V} (hv : A v v) (hu : ¬ A u u)
    (h : deg A v ≤ deg A u) :
    ∃ B : V → V → Prop, (∀ x y, B x y → B y x) ∧ (∀ x, deg B x = deg A x) ∧
      ∀ x, B x x ↔ x = u ∨ (A x x ∧ x ≠ v) := by
  sorry

end Graphs

/-- Some graph on `M` vertices with at most one loop at each has degrees `f 0, ..., f (M - 1)`. -/
def Realizable (M : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ A : Fin M → Fin M → Prop, (∀ x y, A x y → A y x) ∧ ∀ v, deg A v = f v

/-- If the degrees do not increase, the loops can be placed on the first `j` vertices, for some `j`. -/
theorem loops_first {M : ℕ} {f : ℕ → ℕ} (hf : Antitone f) (h : Realizable M f) :
    ∃ j, ∃ A : Fin M → Fin M → Prop, (∀ x y, A x y → A y x) ∧ (∀ v, deg A v = f v) ∧
      ∀ v : Fin M, A v v ↔ (v : ℕ) < j := by
  sorry

variable {μ : YoungDiagram}

/-- **The theorem of Cairns and Mendan.** The rows of `μ` are the parts of a partition of an even number, and
`μ.colLen 0` is the number of parts. -/
theorem cairns_mendan (μ : YoungDiagram) (he : Even μ.card) :
    Realizable (μ.colLen 0) μ.rowLen ↔ ∀ j, 1 ≤ j → j ≤ μ.colLen 0 →
      ∑ i ∈ range j, μ.rowLen i ≤ j * (j + 1) + ∑ i ∈ Ico j (μ.colLen 0), min (μ.rowLen i) j := by
  sorry


/-! ### The table of the paper -/

/-- The values `a(0), a(1), …, a(36)` of the table of the paper. -/
def table : List Nat :=
  [0, 0, 1, 3, 7, 14, 28, 51, 91, 156, 260, 425, 680, 1068, 1654, 2524, 3802, 5668, 8350, 12190, 17634, 25306,
    36011, 50902, 71441, 99642, 138107, 190362, 260939, 355903, 482975, 652422, 877394, 1174986, 1567065, 2081872,
    2755491]

/-- The partitions of `2n` that fail some inequality of Cairns and Mendan. -/
def count (n : Nat) : Nat := PartitionLists.count (fun l => !PartitionLists.ineqs 2 l) (2 * n)

/-- The program gives the value of the table for each `n` from `0` to `k - 1`. The paper needs `check 37`. -/
def check (k : Nat) : Bool := (List.range k).all fun n => count n == table.getD n 0

/-- The parts of `p` are the degrees of a graph with at most one loop at each vertex, the part with index `i`
(largest first) at the vertex `i`. -/
def LoopGraphical {N : ℕ} (p : Nat.Partition N) : Prop :=
  Realizable p.parts.card fun i => (p.parts.sort (· ≥ ·)).getD i 0

open Classical in
/-- **The table.** If the program `check 37` returns `true`, the number of partitions of `2n` that are not
loop-graphical is the value of the table for `0 ≤ n ≤ 36`. The compiled program `partition_values` ran it and it
returned `true`. -/
theorem values (h : check 37 = true) {n : ℕ} (h2 : n ≤ 36) :
    (univ.filter fun p : Nat.Partition (2 * n) => ¬ LoopGraphical p).card = table.getD n 0 := by
  sorry

end DegreesWithLoops
