/-!
The entanglement-assisted qubit codes of length 12: the statements, without their proofs.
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

/-! ### The code [[12,5,4;1]] -/

namespace EaCodes.C12_5_4_1

def gens : List Pauli :=
  [(3313, 3472), (3472, 353), (434, 1616), (1616, 2018),
   (6180, 3808), (3808, 5828), (2968, 5904), (5904, 7304)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(4, 0)]

def vs : List (Nat × Nat) :=
  [(0, 4)]

/-- Products of generators whose channel parts form 1 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 4 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 4 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (2056, 5)

/-- The 8 generators commute pairwise on the 13 qubits. -/
theorem commute (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
    anti 13 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 4) (ht : t < 2 ^ 4)
    (h : prod gen 4 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 1 anticommuting pairs, so it needs 1 ebits. -/
theorem ebits (k : Nat) (hk : k < 1) (l : Nat) (hl : l < 1) :
    anti 12 (U k) (V l) = decide (k = l) ∧ anti 12 (U k) (U l) = false ∧
    anti 12 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 4 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 12) (h2 : e.2 < 2 ^ 12) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 8 → anti 13 e (gen i) = false) : 4 ≤ weight 12 e := by
  sorry

/-- An error on exactly 4 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 4. -/
theorem distance_attained : logical.1 < 2 ^ 12 ∧ logical.2 < 2 ^ 12 ∧ weight 12 logical = 4 ∧
    (∀ i, i < 8 → anti 13 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 4 → t < 2 ^ 4 → prod gen 4 s t ≠ logical) := by
  sorry

end EaCodes.C12_5_4_1
