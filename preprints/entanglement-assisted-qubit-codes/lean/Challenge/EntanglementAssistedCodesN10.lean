/-!
The entanglement-assisted qubit codes of length 10: the statements, without their proofs.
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

/-! ### The code [[10,3,5;3]] -/

namespace EaCodes.C10_3_5_3

def gens : List Pauli :=
  [(1793, 96), (96, 1889), (546, 1248), (1248, 1730),
   (3716, 992), (992, 3428), (4456, 3520), (3520, 7336),
   (7472, 8096), (8096, 656)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (5, 0), (8, 4)]

def vs : List (Nat × Nat) :=
  [(0, 1), (0, 5), (4, 12)]

/-- Products of generators whose channel parts form 3 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 5 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 5 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (531, 20)

/-- The 10 generators commute pairwise on the 13 qubits. -/
theorem commute (i : Nat) (hi : i < 10) (j : Nat) (hj : j < 10) :
    anti 13 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 5) (ht : t < 2 ^ 5)
    (h : prod gen 5 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 3 anticommuting pairs, so it needs 3 ebits. -/
theorem ebits (k : Nat) (hk : k < 3) (l : Nat) (hl : l < 3) :
    anti 10 (U k) (V l) = decide (k = l) ∧ anti 10 (U k) (U l) = false ∧
    anti 10 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 5 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 10) (h2 : e.2 < 2 ^ 10) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 10 → anti 13 e (gen i) = false) : 5 ≤ weight 10 e := by
  sorry

/-- An error on exactly 5 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 5. -/
theorem distance_attained : logical.1 < 2 ^ 10 ∧ logical.2 < 2 ^ 10 ∧ weight 10 logical = 5 ∧
    (∀ i, i < 10 → anti 13 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 5 → t < 2 ^ 5 → prod gen 5 s t ≠ logical) := by
  sorry

end EaCodes.C10_3_5_3
