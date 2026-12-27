/-!
# The program of Kohnert for the number of graphical partitions

No imports and no proofs: this file is the program that runs. `run p` computes, modulo `p`, the number of
graphical partitions of `2n` for every `n ≤ 860` with the recurrence of Kohnert. It keeps the sums `S(m, n, k, l)` of
the numbers `P(m, i, n, j)`, `i ≤ k`, `j ≤ l`, of pairs of lists of columns (`Pairs.Pf`), one layer for each weight `m`.
-/

namespace GraphicalPartitionsFormula.Kohnert

/-- The largest weight `2n`. -/
def W : Nat := 1720
/-- The largest side of a Durfee square of a partition of at most `W`. -/
def D : Nat := 41

/-- `L[n][k][l]`: the sums `S(m, n, k, l)` of one weight `m`, modulo `p`. -/
abbrev Layer := Array (Array (Array Nat))

def getS (L : Layer) (n k l : Nat) : Nat := ((L.getD n #[]).getD k #[]).getD l 0

/-- The number `P(m, k, n, l)`, modulo `p`, from the layer `src` of weight `m - k`. -/
def pval (m n k l : Nat) (src : Layer) : Nat :=
  if k = 0 then (if m = 0 ∧ n = 0 ∧ l = 0 then 1 else 0)
  else if n ≤ m ∧ k ≤ m ∧ l ≤ n then getS src (n - l) k l else 0

/-- Running sums modulo `p`. -/
def runSum (p : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | a, x :: xs => ((a + x) % p) :: runSum p ((a + x) % p) xs

/-- The rows `k` to `D` of the sums for `m` and `n`, with `prev` the row `k - 1`. -/
def rows (p m n : Nat) (srcs : Array Layer) (prev : List Nat) : Nat → Nat → List (Array Nat)
  | 0, _ => []
  | fuel + 1, k =>
    let row := List.zipWith (fun a b => (a + b) % p) prev
      (runSum p 0 ((List.range (D + 1)).map fun l => pval m n k l (srcs.getD (k - 1) #[])))
    row.toArray :: rows p m n srcs row fuel (k + 1)

/-- The layer of weight `m`; `win[j]` is the layer of weight `m - 1 - j`. -/
def layer (p m : Nat) (win : Array Layer) : Layer :=
  ((List.range (W / 2 + 1)).map fun n =>
    if n ≤ m ∧ m + n ≤ W then (rows p m n win (List.replicate (D + 1) 0) (D + 1) 0).toArray else #[]).toArray

/-- What the weight `m` adds to the number for `2t`. -/
def contrib (p m t : Nat) (L : Layer) : Nat :=
  (List.range D).foldl (fun s d' =>
    let d := d' + 1
    if d * (d - 1) + m ≤ 2 * t then
      (s + getS L (2 * t - d * (d - 1) - m) d d + p - getS L (2 * t - d * (d - 1) - m) d (d - 1)) % p
    else s) 0

/-- One weight more. -/
def step (p : Nat) (st : List Layer × Array Nat) (m : Nat) : List Layer × Array Nat :=
  let L := layer p m st.1.toArray
  ((L :: st.1).take D, ((List.range (W / 2 + 1)).map fun t => (st.2.getD t 0 + contrib p m t L) % p).toArray)

/-- The numbers of graphical partitions of `2t`, `t ≤ 860`, modulo `p`, without `t = 0`. -/
def run (p : Nat) : Array Nat :=
  ((List.range (W + 1)).foldl (step p) ([], (List.replicate (W / 2 + 1) 0).toArray)).2

end GraphicalPartitionsFormula.Kohnert
