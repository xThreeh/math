/-!
The entanglement-assisted qubit codes of length 16: the statements, without their proofs.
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

/-! ### The code [[16,3,6;1]] -/

namespace EaCodes.C16_3_6_1

def gens : List Pauli :=
  [(66945, 37760), (37760, 103937), (56962, 58240), (58240, 15618),
   (17668, 6784), (6784, 24452), (128648, 55808), (55808, 76936),
   (126608, 8960), (8960, 118160), (32416, 63744), (63744, 34720),
   (67392, 28672), (28672, 96064)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0)]

def vs : List (Nat × Nat) :=
  [(0, 1)]

/-- Products of generators whose channel parts form 1 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 7 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 7 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (32817, 43)

/-- The 14 generators commute pairwise on the 17 qubits. -/
theorem commute (i : Nat) (hi : i < 14) (j : Nat) (hj : j < 14) :
    anti 17 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 7) (ht : t < 2 ^ 7)
    (h : prod gen 7 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 1 anticommuting pairs, so it needs 1 ebits. -/
theorem ebits (k : Nat) (hk : k < 1) (l : Nat) (hl : l < 1) :
    anti 16 (U k) (V l) = decide (k = l) ∧ anti 16 (U k) (U l) = false ∧
    anti 16 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 6 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 16) (h2 : e.2 < 2 ^ 16) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 14 → anti 17 e (gen i) = false) : 6 ≤ weight 16 e := by
  sorry

/-- An error on exactly 6 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 6. -/
theorem distance_attained : logical.1 < 2 ^ 16 ∧ logical.2 < 2 ^ 16 ∧ weight 16 logical = 6 ∧
    (∀ i, i < 14 → anti 17 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 7 → t < 2 ^ 7 → prod gen 7 s t ≠ logical) := by
  sorry

end EaCodes.C16_3_6_1

/-! ### The code [[16,5,8;9]] -/

namespace EaCodes.C16_5_8_9

def gens : List Pauli :=
  [(70657, 53248), (53248, 115713), (200706, 41984), (304128, 111618),
   (161796, 326656), (64512, 164868), (692232, 326656), (1113088, 158728),
   (617488, 1336320), (287744, 722960), (3399712, 1351680), (6856704, 737312),
   (16390208, 1049600), (22807552, 531520), (405632, 3898368), (3767296, 5721216),
   (8183040, 20154368), (8226816, 13587712), (4767232, 5373952), (6422528, 7257600)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0), (0, 3), (12, 0),
   (0, 12), (63, 12), (51, 63), (89, 63),
   (63, 102)]

def vs : List (Nat × Nat) :=
  [(0, 1), (0, 4), (7, 0), (0, 22),
   (26, 0), (153, 16), (47, 133), (41, 426),
   (387, 41)]

/-- Products of generators whose channel parts form 9 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 10 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 10 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (33287, 303)

/-- The 20 generators commute pairwise on the 25 qubits. -/
theorem commute (i : Nat) (hi : i < 20) (j : Nat) (hj : j < 20) :
    anti 25 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 10) (ht : t < 2 ^ 10)
    (h : prod gen 10 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 9 anticommuting pairs, so it needs 9 ebits. -/
theorem ebits (k : Nat) (hk : k < 9) (l : Nat) (hl : l < 9) :
    anti 16 (U k) (V l) = decide (k = l) ∧ anti 16 (U k) (U l) = false ∧
    anti 16 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 8 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 16) (h2 : e.2 < 2 ^ 16) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 20 → anti 25 e (gen i) = false) : 8 ≤ weight 16 e := by
  sorry

/-- An error on exactly 8 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 8. -/
theorem distance_attained : logical.1 < 2 ^ 16 ∧ logical.2 < 2 ^ 16 ∧ weight 16 logical = 8 ∧
    (∀ i, i < 20 → anti 25 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 10 → t < 2 ^ 10 → prod gen 10 s t ≠ logical) := by
  sorry

end EaCodes.C16_5_8_9

/-! ### The code [[16,6,6;4]] -/

namespace EaCodes.C16_6_6_4

def gens : List Pauli :=
  [(120705, 47104), (178176, 28545), (3586, 160000), (28928, 98050),
   (417284, 54144), (250752, 298372), (112520, 144000), (144000, 99592),
   (730256, 166656), (101120, 634768), (712352, 182400), (247936, 595488),
   (472512, 27520), (93056, 286272)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (4, 1), (19, 1)]

def vs : List (Nat × Nat) :=
  [(0, 2), (2, 0), (1, 5), (1, 18)]

/-- Products of generators whose channel parts form 4 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 7 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 7 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (32796, 53)

/-- The 14 generators commute pairwise on the 20 qubits. -/
theorem commute (i : Nat) (hi : i < 14) (j : Nat) (hj : j < 14) :
    anti 20 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 7) (ht : t < 2 ^ 7)
    (h : prod gen 7 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 4 anticommuting pairs, so it needs 4 ebits. -/
theorem ebits (k : Nat) (hk : k < 4) (l : Nat) (hl : l < 4) :
    anti 16 (U k) (V l) = decide (k = l) ∧ anti 16 (U k) (U l) = false ∧
    anti 16 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 6 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 16) (h2 : e.2 < 2 ^ 16) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 14 → anti 20 e (gen i) = false) : 6 ≤ weight 16 e := by
  sorry

/-- An error on exactly 6 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 6. -/
theorem distance_attained : logical.1 < 2 ^ 16 ∧ logical.2 < 2 ^ 16 ∧ weight 16 logical = 6 ∧
    (∀ i, i < 14 → anti 20 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 7 → t < 2 ^ 7 → prod gen 7 s t ≠ logical) := by
  sorry

end EaCodes.C16_6_6_4

/-! ### The code [[16,7,6;5]] -/

namespace EaCodes.C16_7_6_5

def gens : List Pauli :=
  [(122625, 6144), (202752, 50945), (420994, 47104), (636928, 54402),
   (225156, 270592), (139520, 806532), (17544, 79360), (79360, 160392),
   (1693968, 471808), (799488, 1960464), (2092832, 472192), (341120, 1956768),
   (151872, 372864), (45184, 975296)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (1, 1), (3, 1), (1, 2),
   (29, 11)]

def vs : List (Nat × Nat) :=
  [(8, 0), (1, 8), (4, 1), (5, 4),
   (11, 22)]

/-- Products of generators whose channel parts form 5 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 7 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 7 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (32883, 66)

/-- The 14 generators commute pairwise on the 21 qubits. -/
theorem commute (i : Nat) (hi : i < 14) (j : Nat) (hj : j < 14) :
    anti 21 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 7) (ht : t < 2 ^ 7)
    (h : prod gen 7 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 5 anticommuting pairs, so it needs 5 ebits. -/
theorem ebits (k : Nat) (hk : k < 5) (l : Nat) (hl : l < 5) :
    anti 16 (U k) (V l) = decide (k = l) ∧ anti 16 (U k) (U l) = false ∧
    anti 16 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 6 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 16) (h2 : e.2 < 2 ^ 16) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 14 → anti 21 e (gen i) = false) : 6 ≤ weight 16 e := by
  sorry

/-- An error on exactly 6 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 6. -/
theorem distance_attained : logical.1 < 2 ^ 16 ∧ logical.2 < 2 ^ 16 ∧ weight 16 logical = 6 ∧
    (∀ i, i < 14 → anti 21 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 7 → t < 2 ^ 7 → prod gen 7 s t ≠ logical) := by
  sorry

end EaCodes.C16_7_6_5

/-! ### The code [[16,9,5;5]] -/

namespace EaCodes.C16_9_5_5

def gens : List Pauli :=
  [(105665, 3968), (3968, 103233), (146562, 63936), (326080, 50498),
   (71108, 259648), (259648, 451460), (748744, 128576), (390720, 563848),
   (896336, 720896), (851968, 437584), (1987552, 458752), (327680, 1922016)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (0, 2), (11, 1),
   (42, 6)]

def vs : List (Nat × Nat) :=
  [(0, 1), (5, 1), (6, 5), (1, 10),
   (6, 44)]

/-- Products of generators whose channel parts form 5 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 6 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 6 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (16422, 14)

/-- The 12 generators commute pairwise on the 21 qubits. -/
theorem commute (i : Nat) (hi : i < 12) (j : Nat) (hj : j < 12) :
    anti 21 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 6) (ht : t < 2 ^ 6)
    (h : prod gen 6 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 5 anticommuting pairs, so it needs 5 ebits. -/
theorem ebits (k : Nat) (hk : k < 5) (l : Nat) (hl : l < 5) :
    anti 16 (U k) (V l) = decide (k = l) ∧ anti 16 (U k) (U l) = false ∧
    anti 16 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 5 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 16) (h2 : e.2 < 2 ^ 16) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 12 → anti 21 e (gen i) = false) : 5 ≤ weight 16 e := by
  sorry

/-- An error on exactly 5 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 5. -/
theorem distance_attained : logical.1 < 2 ^ 16 ∧ logical.2 < 2 ^ 16 ∧ weight 16 logical = 5 ∧
    (∀ i, i < 12 → anti 21 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 6 → t < 2 ^ 6 → prod gen 6 s t ≠ logical) := by
  sorry

end EaCodes.C16_9_5_5
