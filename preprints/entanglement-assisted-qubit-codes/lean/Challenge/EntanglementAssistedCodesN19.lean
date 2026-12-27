/-!
The entanglement-assisted qubit codes of length 19: the statements, without their proofs.
-/

namespace EaCodes

abbrev Pauli := Nat × Nat

/-- Parity of `f 0, ..., f (k - 1)`. -/
def par : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, f => (par k f ^^ f k)

/-- How many of `f 0, ..., f (k - 1)` are true. -/
def count : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => count k f + (bif f k then 1 else 0)

/-- Whether two operators anticommute on the first `n` qubits. -/
def anti (n : Nat) (a b : Pauli) : Bool :=
  par n (fun q => ((a.1.testBit q && b.2.testBit q) ^^ (a.2.testBit q && b.1.testBit q)))

/-- Product, up to phase. -/
def mul (a b : Pauli) : Pauli := (a.1 ^^^ b.1, a.2 ^^^ b.2)

/-- Number of the first `n` qubits on which the operator is not the identity. -/
def weight (n : Nat) (a : Pauli) : Nat := count n (fun q => (a.1.testBit q || a.2.testBit q))

def pick (b : Bool) (a : Pauli) : Pauli := bif b then a else (0, 0)

/-- Product of the generators `g (2 l)` for the bits `l` of `s` and `g (2 l + 1)` for those of `t`. -/
def prod (g : Nat → Pauli) : Nat → Nat → Nat → Pauli
  | 0, _, _ => (0, 0)
  | k + 1, s, t =>
    mul (prod g k s t) (mul (pick (s.testBit k) (g (2 * k))) (pick (t.testBit k) (g (2 * k + 1))))

end EaCodes

/-! ### The code [[19,7,6;4]] -/

namespace EaCodes.C19_7_6_4

def gens : List Pauli :=
  [(827393, 410112), (410112, 713217), (1981954, 592128), (592128, 1521410),
   (3046660, 656128), (656128, 2391556), (8350728, 971520), (971520, 7454472),
   (2926096, 4708096), (4708096, 7041296), (222240, 6806528), (6806528, 6600736),
   (204864, 5344512), (5344512, 5418304), (7255680, 6413312), (6413312, 1010304)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1), (5, 1), (15, 1)]

def vs : List (Nat × Nat) :=
  [(0, 1), (1, 2), (1, 4), (1, 14)]

/-- Products of generators whose channel parts form 4 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 8 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 8 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (327685, 262228)

/-- The 16 generators commute pairwise on the 23 qubits. -/
theorem commute (i : Nat) (hi : i < 16) (j : Nat) (hj : j < 16) :
    anti 23 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 8) (ht : t < 2 ^ 8)
    (h : prod gen 8 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 4 anticommuting pairs, so it needs 4 ebits. -/
theorem ebits (k : Nat) (hk : k < 4) (l : Nat) (hl : l < 4) :
    anti 19 (U k) (V l) = decide (k = l) ∧ anti 19 (U k) (U l) = false ∧
    anti 19 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 6 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 19) (h2 : e.2 < 2 ^ 19) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 16 → anti 23 e (gen i) = false) : 6 ≤ weight 19 e := by
  sorry

/-- An error on exactly 6 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 6. -/
theorem distance_attained : logical.1 < 2 ^ 19 ∧ logical.2 < 2 ^ 19 ∧ weight 19 logical = 6 ∧
    (∀ i, i < 16 → anti 23 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 8 → t < 2 ^ 8 → prod gen 8 s t ≠ logical) := by
  sorry

end EaCodes.C19_7_6_4
