section

namespace A013927

/-- A single adjacent transposition in Winkler's "Sorting pairs in bins" (OEIS A013927).
    `boundary` is 0-based index `i` (between pile `i` and pile `i + 1`).
    `leftSecond` selects the second card of pile `i` (else the first).
    `rightSecond` selects the second card of pile `i + 1` (else the first). -/
structure Move where
  boundary : Nat
  leftSecond : Bool
  rightSecond : Bool
deriving DecidableEq, Repr

/-- Starting state in destination labels: `[n, n], [n - 1, n - 1], ..., [1, 1]`. -/
def initState (n : Nat) : List (Nat × Nat) :=
  (List.range n).map (fun i => (n - i, n - i))

/-- Goal state in destination labels: `[1, 1], [2, 2], ..., [n, n]`. -/
def goalState (n : Nat) : List (Nat × Nat) :=
  (List.range n).map (fun i => (i + 1, i + 1))

/-- Execute a single adjacent card transposition on state `s`.
    Rejects out-of-range boundaries and swaps of two equal cards. -/
def stepMove (s : List (Nat × Nat)) (m : Move) : Option (List (Nat × Nat)) :=
  match s[m.boundary]?, s[m.boundary + 1]? with
  | some p, some q =>
    let x := if m.leftSecond then p.2 else p.1
    let z := if m.leftSecond then p.1 else p.2
    let y := if m.rightSecond then q.2 else q.1
    let w := if m.rightSecond then q.1 else q.2
    if x == y then none
    else
      some ((s.set m.boundary (y, z)).set (m.boundary + 1) (x, w))
  | _, _ => none

/-- Execute a sequence of moves from state `s`. -/
def applyMoves : List (Nat × Nat) → List Move → Option (List (Nat × Nat))
  | s, [] => some s
  | s, m :: ms =>
    match stepMove s m with
    | some s' => applyMoves s' ms
    | none => none

/-- Predicate asserting that `seq` is a legal move sequence solving OEIS A013927 for size `n`. -/
def ReachesGoal (n : Nat) (seq : List Move) : Prop :=
  applyMoves (initState n) seq = some (goalState n)

end A013927

end

section

namespace A013927

/-- Winkler's general lower bound for OEIS A013927 (Strehler Theorem 3):
    for every `n ≥ 2` and every legal sequence reversing `{1,1},...,{n,n}`,
    `2 * n * n ≤ 3 * seq.length + n`, i.e., `seq.length ≥ ceil(n * (2 * n - 1) / 3)`. -/
theorem winkler_lower_bound (n : Nat) (hn : 2 ≤ n) (seq : List Move) (h : ReachesGoal n seq) :
    2 * n * n ≤ 3 * seq.length + n := by
  sorry

end A013927

end

section

namespace A013927

/-- Exact value OEIS A013927(24) = 376: constructive witness plus Winkler lower bound. -/
theorem exact_a_24 :
    (∃ seq, ReachesGoal 24 seq ∧ seq.length = 376) ∧
    (∀ seq, ReachesGoal 24 seq → 376 ≤ seq.length) := by
  sorry

/-- Exact value OEIS A013927(26) = 442: constructive witness plus Winkler lower bound. -/
theorem exact_a_26 :
    (∃ seq, ReachesGoal 26 seq ∧ seq.length = 442) ∧
    (∀ seq, ReachesGoal 26 seq → 442 ≤ seq.length) := by
  sorry

end A013927

end

section

namespace A013927

/-- Exact value A013927(40) = 1054: explicit witness plus the lower bound for every n. -/
theorem exact_a_40 :
    (∃ seq, ReachesGoal 40 seq ∧ seq.length = 1054) ∧
    (∀ seq, ReachesGoal 40 seq → 1054 ≤ seq.length) := by
  sorry

end A013927

end
