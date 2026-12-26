/-!
The entanglement-assisted qubit codes of length 13: the statements, without their proofs.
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

/-! ### The code [[13,3,7;6]] -/

namespace EaCodes.C13_3_7_6

def gens : List Pauli :=
  [(12289, 3584), (3584, 15873), (30466, 15360), (15360, 19202),
   (59908, 17408), (82944, 11780), (7176, 47360), (14592, 107784),
   (202512, 768), (99072, 136208), (268320, 106752), (8448, 342304),
   (181056, 519680), (486912, 339264), (82560, 334080), (366848, 318336)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1), (7, 3), (3, 4),
   (19, 4), (33, 8)]

def vs : List (Nat × Nat) :=
  [(0, 1), (1, 2), (8, 1), (9, 8),
   (4, 23), (8, 41)]

/-- Products of generators whose channel parts form 6 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 8 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 8 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (4273, 138)

/-- The 16 generators commute pairwise on the 19 qubits. -/
theorem commute (i : Nat) (hi : i < 16) (j : Nat) (hj : j < 16) :
    anti 19 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 8) (ht : t < 2 ^ 8)
    (h : prod gen 8 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 6 anticommuting pairs, so it needs 6 ebits. -/
theorem ebits (k : Nat) (hk : k < 6) (l : Nat) (hl : l < 6) :
    anti 13 (U k) (V l) = decide (k = l) ∧ anti 13 (U k) (U l) = false ∧
    anti 13 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 13) (h2 : e.2 < 2 ^ 13) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 16 → anti 19 e (gen i) = false) : 7 ≤ weight 13 e := by
  sorry

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 13 ∧ logical.2 < 2 ^ 13 ∧ weight 13 logical = 7 ∧
    (∀ i, i < 16 → anti 19 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 8 → t < 2 ^ 8 → prod gen 8 s t ≠ logical) := by
  sorry

end EaCodes.C13_3_7_6

/-! ### The code [[13,4,7;7]] -/

namespace EaCodes.C13_4_7_7

def gens : List Pauli :=
  [(10753, 7168), (7168, 13825), (24578, 9984), (9984, 18178),
   (52740, 25344), (25344, 44292), (102152, 13824), (144896, 47368),
   (57360, 146688), (15616, 122128), (178464, 168960), (234496, 77088),
   (488768, 78592), (602880, 214592), (194688, 369408), (238336, 1006464)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1), (6, 2), (14, 3),
   (3, 13), (77, 24), (24, 85)]

def vs : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 4), (2, 22),
   (20, 2), (135, 29), (154, 135)]

/-- Products of generators whose channel parts form 7 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 8 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 8 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (4249, 121)

/-- The 16 generators commute pairwise on the 20 qubits. -/
theorem commute (i : Nat) (hi : i < 16) (j : Nat) (hj : j < 16) :
    anti 20 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 8) (ht : t < 2 ^ 8)
    (h : prod gen 8 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 7 anticommuting pairs, so it needs 7 ebits. -/
theorem ebits (k : Nat) (hk : k < 7) (l : Nat) (hl : l < 7) :
    anti 13 (U k) (V l) = decide (k = l) ∧ anti 13 (U k) (U l) = false ∧
    anti 13 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 13) (h2 : e.2 < 2 ^ 13) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 16 → anti 20 e (gen i) = false) : 7 ≤ weight 13 e := by
  sorry

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 13 ∧ logical.2 < 2 ^ 13 ∧ weight 13 logical = 7 ∧
    (∀ i, i < 16 → anti 20 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 8 → t < 2 ^ 8 → prod gen 8 s t ≠ logical) := by
  sorry

end EaCodes.C13_4_7_7

/-! ### The code [[13,7,4;2]] -/

namespace EaCodes.C13_7_4_2

def gens : List Pauli :=
  [(10065, 7552), (7552, 15057), (26034, 15408), (15408, 22914),
   (6708, 4448), (4448, 2900), (22184, 10208), (10208, 29000)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1)]

def vs : List (Nat × Nat) :=
  [(0, 1), (1, 2)]

/-- Products of generators whose channel parts form 2 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 4 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 4 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (2055, 3)

/-- The 8 generators commute pairwise on the 15 qubits. -/
theorem commute (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
    anti 15 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 4) (ht : t < 2 ^ 4)
    (h : prod gen 4 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 2 anticommuting pairs, so it needs 2 ebits. -/
theorem ebits (k : Nat) (hk : k < 2) (l : Nat) (hl : l < 2) :
    anti 13 (U k) (V l) = decide (k = l) ∧ anti 13 (U k) (U l) = false ∧
    anti 13 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 4 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 13) (h2 : e.2 < 2 ^ 13) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 8 → anti 15 e (gen i) = false) : 4 ≤ weight 13 e := by
  sorry

/-- An error on exactly 4 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 4. -/
theorem distance_attained : logical.1 < 2 ^ 13 ∧ logical.2 < 2 ^ 13 ∧ weight 13 logical = 4 ∧
    (∀ i, i < 8 → anti 15 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 4 → t < 2 ^ 4 → prod gen 4 s t ≠ logical) := by
  sorry

end EaCodes.C13_7_4_2
