import Mathlib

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


open Finset SimpleGraph

namespace ForcedSplits

/-- The multiset of the degrees of a finite graph. -/
noncomputable def degs {V : Type} [Fintype V] (G : SimpleGraph V) : Multiset ℕ :=
  (univ : Finset V).val.map fun v => (G.neighborSet v).ncard

/-- `s` is the multiset of the degrees of a simple graph. -/
def Graphical (s : Multiset ℕ) : Prop := ∃ (k : ℕ) (G : SimpleGraph (Fin k)), degs G = s

/-- Every simple graph with degrees `s` is connected. -/
def ForciblyConnected (s : Multiset ℕ) : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin k)), degs G = s → G.Connected

/-- A nonempty multiset is forcibly connected if and only if it is not the sum of two nonempty
graphical multisets. -/
theorem forciblyConnected_iff {s : Multiset ℕ} (hs : s ≠ 0) :
    ForciblyConnected s ↔ ¬ ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ a + b = s ∧ Graphical a ∧ Graphical b := by
  sorry

/-- One of the two lists of a split has at least two elements and leaves room for a vertex of degree `m` and its
neighbors in the other one. -/
theorem exists_small_split {s : Multiset ℕ} (h0 : 0 ∉ s) {m : ℕ} (hm : m ∈ s)
    (h : ¬ ForciblyConnected s) :
    ∃ a b, b ≠ 0 ∧ a + b = s ∧ Graphical a ∧ Graphical b ∧ 2 ≤ a.card ∧ a.card + m + 1 ≤ s.card := by
  sorry

/-- Positive degrees with an element `m` and at most `m + 2` elements are forcibly connected. -/
theorem forciblyConnected_of_card_le {s : Multiset ℕ} (h0 : 0 ∉ s) {m : ℕ} (hm : m ∈ s)
    (hc : s.card ≤ m + 2) : ForciblyConnected s := by
  sorry


/-! ### The table of the paper -/

/-- Some way to take from `l`, for each value, some of its copies to the end of `a` and the others to the end of `b`,
gives lists that `test` accepts. A value of at least `t` is never taken to `a`, and `a` never gets more than `t`
elements. The first argument bounds the number of steps; the length of `l` is enough. -/
def search (test : List Nat → List Nat → Bool) (t : Nat) : Nat → List Nat → List Nat → List Nat → Bool
  | _, [], a, b => test a b
  | 0, _ :: _, _, _ => false
  | f + 1, v :: r, a, b =>
    let c := (v :: r).count v
    let top := if v < t then min c (t - a.length) else 0
    (List.range (top + 1)).any fun j =>
      search test t f (r.filter (· != v)) (a ++ List.replicate j v) (b ++ List.replicate (c - j) v)

/-- The test of Erdős and Gallai: the sum is even and the inequalities hold for the numbers, largest first. -/
def graphical (w : List Nat) : Bool :=
  PartitionLists.total w % 2 == 0 && PartitionLists.ineqs 0 (w.mergeSort fun x y => decide (x ≥ y))

/-- The partition `l`, largest first, is graphical and is not the union of two graphical lists `a` and `b`, with at
least two elements in `a` and room for a vertex of largest degree and its neighbors in `b`. -/
def forced (l : List Nat) : Bool :=
  let m := l.headD 0
  let L := l.length
  graphical l && !search (fun a b => decide (2 ≤ a.length) && decide (a.length + m + 1 ≤ L) && graphical a &&
    graphical b) (L - m - 1) L l [] []

/-- The values `a(0), a(1), …, a(40)` of the table of the paper. -/
def table : List Nat :=
  [1, 1, 1, 3, 4, 8, 13, 21, 33, 54, 81, 124, 187, 273, 404, 586, 841, 1189, 1703, 2359, 3308, 4554, 6296, 8561,
    11690, 15748, 21279, 28453, 38000, 50389, 66843, 87921, 115557, 151184, 197182, 256347, 332251, 429154, 552836,
    710484, 909945]

/-- The partitions of `2n` that `forced` accepts. -/
def count (n : Nat) : Nat := PartitionLists.count forced (2 * n)

/-- The program gives the value of the table for each `n` from `1` to `k`. The paper needs `check 40`. -/
def check (k : Nat) : Bool := (List.range k).all fun i => count (i + 1) == table.getD (i + 1) 0

open Classical in
/-- **The table.** If the program `check 40` returns `true`, the number of forcibly connected graphical partitions of
`2n` is the value of the table for `1 ≤ n ≤ 40`. The compiled program `partition_values` ran it and it returned
`true`. -/
theorem values (h : check 40 = true) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 40) :
    (univ.filter fun p : Nat.Partition (2 * n) => Graphical p.parts ∧ ForciblyConnected p.parts).card =
      table.getD n 0 := by
  sorry

end ForcedSplits
