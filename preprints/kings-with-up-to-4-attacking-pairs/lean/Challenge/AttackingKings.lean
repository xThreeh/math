import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

namespace AttackingKings

open Finset

/-- Two different squares, written in reading order, share a side or a corner. -/
def Attack (p q : ℕ × ℕ) : Prop :=
  (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1

instance (p q : ℕ × ℕ) : Decidable (Attack p q) := by unfold Attack; infer_instance

/-- The number of attacking pairs of a set of squares. Each pair is counted once, in reading order. -/
def pairs (S : Finset (ℕ × ℕ)) : ℕ := ((S ×ˢ S).filter fun x => Attack x.1 x.2).card

/-- The occupied columns of a row. -/
def row (S : Finset (ℕ × ℕ)) (r : ℕ) : Finset ℕ := (S.filter fun p => p.1 = r).image Prod.snd

/-- The pairs of consecutive columns. -/
def inside (B : Finset ℕ) : ℕ := (B.filter fun x => x + 1 ∈ B).card

/-- The pairs of columns at distance at most one. -/
def between (A B : Finset ℕ) : ℕ :=
  ((A ×ˢ B).filter fun x => x.1 ≤ x.2 + 1 ∧ x.2 ≤ x.1 + 1).card

/-- The board with `r` rows and `n` columns. -/
def board (r n : ℕ) : Finset (ℕ × ℕ) := range r ×ˢ range n

/-- Placements on `r + 1` rows with `j` attacking pairs whose last row is `B`. -/
def f (n r : ℕ) (B : Finset ℕ) (j : ℕ) : ℕ :=
  ((board (r + 1) n).powerset.filter fun S => row S r = B ∧ pairs S = j).card

/-- Placements on `r + 1` rows with `j` attacking pairs. -/
def e (n r j : ℕ) : ℕ := ((board (r + 1) n).powerset.filter fun S => pairs S = j).card

/-- The first row. -/
theorem first_row (n : ℕ) {B : Finset ℕ} (hB : B ⊆ range n) (j : ℕ) :
    f n 0 B j = if j = inside B then 1 else 0 := by
  sorry

/-- The recurrence of the rows. The condition says that the terms with a negative number of pairs vanish. -/
theorem next_row (n r : ℕ) {B : Finset ℕ} (hB : B ⊆ range n) (j : ℕ) :
    f n (r + 1) B j = ∑ A ∈ (range n).powerset,
      if inside B + between A B ≤ j then f n r A (j - inside B - between A B) else 0 := by
  sorry

/-- The sum over the last row. -/
theorem last_row (n r j : ℕ) : e n r j = ∑ B ∈ (range n).powerset, f n r B j := by
  sorry

/-- The pairs that a new square `k` adds, read from the occupation `m` of the last `n + 1` squares. -/
def gain (n k m : Nat) : Nat :=
  (if k % n ≠ 0 ∧ m.testBit n = true then 1 else 0) + (if n ≤ k ∧ k % n ≠ 0 ∧ m.testBit 0 = true then 1 else 0) +
    (if n ≤ k ∧ m.testBit 1 = true then 1 else 0) + (if n ≤ k ∧ k % n + 1 < n ∧ m.testBit 2 = true then 1 else 0)

/-- The number at the place of the mask `m` and of `j` pairs. -/
def val (a : Array Nat) (m j : Nat) : Nat := a.getD (5 * m + j) 0

/-- One square more. -/
def next (n k : Nat) (a : Array Nat) : Array Nat :=
  Array.ofFn fun i : Fin (5 * Nat.pow 2 (n + 1)) =>
    let m := i.1 / 5
    let j := i.1 % 5
    let q := 2 * (m % Nat.pow 2 n)
    if m.testBit n = true then
      (if gain n k q ≤ j then val a q (j - gain n k q) else 0) +
        (if gain n k (q + 1) ≤ j then val a (q + 1) (j - gain n k (q + 1)) else 0)
    else val a q j + val a (q + 1) j

/-- The counts after `k` squares, for `j ≤ 4` attacking pairs. -/
def run (n : Nat) : Nat → Array Nat
  | 0 => Array.ofFn fun i : Fin (5 * Nat.pow 2 (n + 1)) => if i.1 = 0 then 1 else 0
  | k + 1 => next n k (run n k)

/-- The sum of `f m` for `m < N`. -/
def total (f : Nat → Nat) (N : Nat) : Nat := (List.range N).foldl (fun s m => s + f m) 0

/-- The program: placements on the `n × n` board with `j` attacking pairs, for `j ≤ 4`. -/
def count (n j : Nat) : Nat := total (fun m => val (run n (n * n)) m j) (Nat.pow 2 (n + 1))

/-- The placements with at most 2, 3 and 4 attacking pairs, from one run of the program. -/
def upTo (n : Nat) : Nat × Nat × Nat :=
  let a := run n (n * n)
  let c := fun j => total (fun m => val a m j) (Nat.pow 2 (n + 1))
  (c 0 + c 1 + c 2, c 0 + c 1 + c 2 + c 3, c 0 + c 1 + c 2 + c 3 + c 4)

/-- The table of the paper: `n` and the placements on the `n × n` board with at most 2, 3 and 4 attacking pairs. -/
def table : List (Nat × Nat × Nat × Nat) :=
  [(10, 22374937712141310, 165241425575605554, 934093756682681338),
   (11, 20515429806763509133, 180685279544049425733, 1212649779795360288807),
   (12, 32886900567986776287465, 341150956286237822530369, 2687404700178041355939917),
   (13, 92829266347237902570835110, 1120594052670623960768667334, 10248429889077222986774065643),
   (14, 461999028885756095816495396549, 6426242333297668298539071716345, 67595112756480446487009607422798),
   (15, 4070144599245348423515975629128501, 64640222808881978812471820352318929,
     775272086024978485507324834831391309),
   (16, 63566011905750866536182980755129585500, 1143623711654773088329588051597506117690,
     15521457105384553152123104445634534154393)]

/-- The program agrees with every row of the table. -/
def check : Bool := table.all fun x => upTo x.1 == x.2

/-- The placements of kings on the `n × n` board with at most `K` attacking pairs. -/
def atMost (K n : ℕ) : ℕ := ∑ j ∈ range (K + 1), e n (n - 1) j

/-- The program counts the placements of kings on the `n × n` board with `j ≤ 4` attacking pairs. -/
theorem count_eq {n j : ℕ} (hn : 3 ≤ n) (hj : j < 5) : count n j = e n (n - 1) j := by
  sorry

/-- If the program answers `true`, the table of the paper is correct. -/
theorem table_of_check (h : check = true) :
    ∀ x ∈ table, atMost 2 x.1 = x.2.1 ∧ atMost 3 x.1 = x.2.2.1 ∧ atMost 4 x.1 = x.2.2.2 := by
  sorry

end AttackingKings
