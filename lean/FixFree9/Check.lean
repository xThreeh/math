/-!
The checker for maximum length 9. A binary word of length `l` and value `x < 2 ^ l` is the number `2 ^ l + x`.
`B` is a bit mask of the words that are used or blocked, and `c` bounds the number of those of length 9.
The definitions use `Nat.rec` and `List.rec` directly, so that the kernel can evaluate them fast.
-/

noncomputable section

namespace FixFree9

/-- Bit `p` of `B`. -/
def tb (B p : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight B p) 1) 1

/-- Mark `p`, and count it if it is new. -/
def mark (B c p : Nat) (k : Nat → Nat → Bool) : Bool :=
  cond (tb B p) (k B c) (k (Nat.lor B (Nat.shiftLeft 1 p)) (Nat.add c 1))

/-- Mark `p` without counting it. -/
def mark0 (B c p : Nat) (k : Nat → Nat → Bool) : Bool :=
  k (Nat.lor B (Nat.shiftLeft 1 p)) c

/-- Add the word `v` of length 8. A word that is not free makes the bound useless. -/
def add8 (B c v : Nat) (k : Nat → Nat → Bool) : Bool :=
  cond (tb B v) (k B 1000)
    (mark0 B c v fun B c => mark B c (Nat.mul 2 v) fun B c => mark B c (Nat.add (Nat.mul 2 v) 1) fun B c =>
      mark B c (Nat.add v 256) fun B c => mark B c (Nat.add v 512) k)

/-- Add the word `v` of length 7. -/
def add7 (B c v : Nat) (k : Nat → Nat → Bool) : Bool :=
  cond (tb B v) (k B 1000)
    (mark0 B c v fun B c =>
      mark0 B c (Nat.mul 2 v) fun B c => mark0 B c (Nat.add (Nat.mul 2 v) 1) fun B c =>
      mark0 B c (Nat.add v 128) fun B c => mark0 B c (Nat.add v 256) fun B c =>
      mark B c (Nat.mul 4 v) fun B c => mark B c (Nat.add (Nat.mul 4 v) 1) fun B c =>
      mark B c (Nat.add (Nat.mul 4 v) 2) fun B c => mark B c (Nat.add (Nat.mul 4 v) 3) fun B c =>
      mark B c (Nat.add v 384) fun B c => mark B c (Nat.add v 512) fun B c =>
      mark B c (Nat.add v 640) fun B c => mark B c (Nat.add v 768) k)

/-- The words of length `m` that start or end with the word `v` of length `l`. -/
def blocked (l v m : Nat) : List Nat :=
  (List.range (2 ^ (m - l))).flatMap fun i => [v * 2 ^ (m - l) + i, 2 ^ m + i * 2 ^ l + (v - 2 ^ l)]

/-- Mark the words of a list, counting those of length 9. -/
def marks (ps : List Nat) : Nat × Nat → Nat × Nat :=
  ps.foldl fun s p => cond (tb s.1 p) s (Nat.lor s.1 (Nat.shiftLeft 1 p), cond (Nat.ble 512 p) (Nat.add s.2 1) s.2)

/-- Add the word `v` of length `l`, for any `l`. -/
def addw (l : Nat) (s : Nat × Nat) (v : Nat) : Nat × Nat :=
  cond (tb s.1 v || Nat.blt v (2 ^ l) || Nat.ble (2 ^ (l + 1)) v) (s.1, 1000)
    (marks ((List.range (9 - l)).flatMap fun d => blocked l v (l + 1 + d))
      (Nat.lor s.1 (Nat.shiftLeft 1 v), s.2))

/-- Add lists of words of lengths `l`, `l + 1`, ... -/
def addAll : Nat → List (List Nat) → Nat × Nat → Nat × Nat
  | _, [], s => s
  | l, ws :: rest, s => addAll (l + 1) rest (ws.foldl (addw l) s)

/-- `n` is in the list of the exceptions. -/
def exc (E : List (List Nat)) (n : List Nat) : Bool := E.any fun e => decide (e = n)

/-- The words of length 8, one after another, with `r` words of length 9 left to place at each step. -/
def chk8 (E : List (List Nat)) (ns : List Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ _ _ _ => false)
    (fun _ ih B c r n d =>
      cond (cond (Nat.ble (Nat.add c r) 512) true (exc E (r :: n :: ns)))
        (cond (Nat.ble 2 r)
          (add8 B c (Nat.add 256 (Nat.mod d 256)) fun B c =>
            ih B c (Nat.sub r 2) (Nat.add n 1) (Nat.div d 256))
          true)
        false)
    fuel

/-- The words of length 7. -/
def chk7 (E : List (List Nat)) (ns : List Nat) (ds : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ _ _ _ => false)
    (fun e _ ih B c r n d =>
      cond (chk8 E (n :: ns) 193 B c r 0 e)
        (cond (Nat.ble 4 r)
          (add7 B c (Nat.add 128 (Nat.mod d 128)) fun B c =>
            ih B c (Nat.sub r 4) (Nat.add n 1) (Nat.div d 128))
          true)
        false)
    ds

/-- The words of length 6. The data gives the word added after each step and what comes below the step. -/
def chk6 (E : List (List Nat)) (ns : List Nat) (ds : List (Nat × Nat × List Nat)) :
    Nat × Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ _ => false)
    (fun e _ ih s r n =>
      cond (chk7 E (n :: ns) e.2.2 s.1 s.2 r 0 e.2.1)
        (cond (Nat.ble 8 r) (ih (addw 6 s e.1) (Nat.sub r 8) (Nat.add n 1)) true)
        false)
    ds

/-- What the counts `n1, n2, ...` take from 384, for words of lengths `l`, `l + 1`, ... -/
def weight : Nat → List (List Nat) → Nat
  | _, [] => 0
  | l, ws :: rest => ws.length * 2 ^ (9 - l) + weight (l + 1) rest

/-- The counts, with the longest length first. -/
def counts (P : List (List Nat)) : List Nat := (P.map List.length).reverse

/-- One start: the words of lengths 1 to 5, and the data for the words of lengths 6 to 8. -/
def chkStart (E : List (List Nat)) (p : List (List Nat) × List (Nat × Nat × List Nat)) : Bool :=
  Nat.ble (weight 1 p.1) 384 &&
    chk6 E (counts p.1) p.2 (addAll 1 p.1 (0, 0)) (Nat.sub 384 (weight 1 p.1)) 0

/-- One code by itself: the words of lengths 1 to 8, with enough free words of length 9. -/
def chkCode (P : List (List Nat)) : Bool :=
  P.length == 8 && Nat.ble (weight 1 P) 384 && Nat.ble ((addAll 1 P (0, 0)).2 + (384 - weight 1 P)) 512

end FixFree9

end
