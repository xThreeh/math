/-!
The entanglement-assisted qubit codes of length 14: the statements, without their proofs.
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

/-! ### The code [[14,3,6;3]] -/

namespace EaCodes.C14_3_6_3

def gens : List Pauli :=
  [(12417, 10880), (10880, 6657), (25346, 11648), (11648, 20098),
   (44164, 15744), (15744, 37124), (108168, 16512), (16512, 124424),
   (96528, 109440), (109440, 53904), (55200, 88192), (88192, 102176),
   (65088, 123136), (123136, 73536)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(2, 0), (4, 0), (12, 2)]

def vs : List (Nat × Nat) :=
  [(0, 2), (0, 4), (2, 14)]

/-- Products of generators whose channel parts form 3 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 7 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 7 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (4181, 36)

/-- The 14 generators commute pairwise on the 17 qubits. -/
theorem commute (i : Nat) (hi : i < 14) (j : Nat) (hj : j < 14) :
    anti 17 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 7) (ht : t < 2 ^ 7)
    (h : prod gen 7 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 3 anticommuting pairs, so it needs 3 ebits. -/
theorem ebits (k : Nat) (hk : k < 3) (l : Nat) (hl : l < 3) :
    anti 14 (U k) (V l) = decide (k = l) ∧ anti 14 (U k) (U l) = false ∧
    anti 14 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 6 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 14) (h2 : e.2 < 2 ^ 14) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 14 → anti 17 e (gen i) = false) : 6 ≤ weight 14 e := by
  sorry

/-- An error on exactly 6 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 6. -/
theorem distance_attained : logical.1 < 2 ^ 14 ∧ logical.2 < 2 ^ 14 ∧ weight 14 logical = 6 ∧
    (∀ i, i < 14 → anti 17 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 7 → t < 2 ^ 7 → prod gen 7 s t ≠ logical) := by
  sorry

end EaCodes.C14_3_6_3

/-! ### The code [[14,5,7;7]] -/

namespace EaCodes.C14_5_7_7

def gens : List Pauli :=
  [(16641, 7424), (7424, 23553), (58370, 13056), (13056, 55042),
   (72196, 23808), (23808, 83716), (238344, 88064), (88064, 195336),
   (346384, 127744), (127744, 309776), (824864, 142848), (142848, 964640),
   (1487168, 984576), (984576, 1685312), (8320, 1224192), (1224192, 1216128)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0), (4, 1), (14, 5),
   (20, 6), (50, 13), (86, 32)]

def vs : List (Nat × Nat) :=
  [(0, 1), (0, 3), (1, 5), (5, 11),
   (6, 18), (13, 63), (32, 118)]

/-- Products of generators whose channel parts form 7 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 8 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 8 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (8312, 178)

/-- The 16 generators commute pairwise on the 21 qubits. -/
theorem commute (i : Nat) (hi : i < 16) (j : Nat) (hj : j < 16) :
    anti 21 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 8) (ht : t < 2 ^ 8)
    (h : prod gen 8 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 7 anticommuting pairs, so it needs 7 ebits. -/
theorem ebits (k : Nat) (hk : k < 7) (l : Nat) (hl : l < 7) :
    anti 14 (U k) (V l) = decide (k = l) ∧ anti 14 (U k) (U l) = false ∧
    anti 14 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 14) (h2 : e.2 < 2 ^ 14) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 16 → anti 21 e (gen i) = false) : 7 ≤ weight 14 e := by
  sorry

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 14 ∧ logical.2 < 2 ^ 14 ∧ weight 14 logical = 7 ∧
    (∀ i, i < 16 → anti 21 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 8 → t < 2 ^ 8 → prod gen 8 s t ≠ logical) := by
  sorry

end EaCodes.C14_5_7_7
