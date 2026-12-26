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

def isHomog (p : Nat × Nat) : Bool :=
  p.1 == p.2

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

/-- Boolean checker for kernel-verified witness evaluation. -/
def checkMoves (n : Nat) (seq : List Move) : Bool :=
  applyMoves (initState n) seq == some (goalState n)

theorem checkMoves_sound {n : Nat} {seq : List Move} (h : checkMoves n seq = true) :
    ReachesGoal n seq := by
  unfold checkMoves ReachesGoal at *
  exact eq_of_beq h

theorem initState_length (n : Nat) : (initState n).length = n := by
  simp [initState]

theorem goalState_length (n : Nat) : (goalState n).length = n := by
  simp [goalState]

theorem stepMove_length {s s' : List (Nat × Nat)} {m : Move}
    (h : stepMove s m = some s') : s'.length = s.length := by
  unfold stepMove at h
  cases hp : s[m.boundary]? with
  | none => simp [hp] at h
  | some p =>
    cases hq : s[m.boundary + 1]? with
    | none => simp [hp, hq] at h
    | some q =>
      rw [hp, hq] at h
      simp only at h
      by_cases hxy : (if m.leftSecond then p.2 else p.1) = (if m.rightSecond then q.2 else q.1)
      · simp [hxy] at h
      · simp [hxy] at h
        subst h
        simp

theorem applyMoves_length {s s' : List (Nat × Nat)} {ms : List Move}
    (h : applyMoves s ms = some s') : s'.length = s.length := by
  induction ms generalizing s with
  | nil =>
    simp [applyMoves] at h
    cases h; rfl
  | cons m ms ih =>
    unfold applyMoves at h
    cases hm : stepMove s m with
    | none => simp [hm] at h
    | some s1 =>
      simp [hm] at h
      have h1 := ih h
      have h2 := stepMove_length hm
      exact h1.trans h2

end A013927
