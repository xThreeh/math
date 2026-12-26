/-!
The entanglement-assisted qubit codes of length 18: the statements, without their proofs.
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

/-! ### The code [[18,6,7;6]] -/

namespace EaCodes.C18_6_7_6

def gens : List Pauli :=
  [(507905, 80384), (80384, 457217), (874498, 429568), (2002432, 251394),
   (3869700, 454656), (7794688, 392196), (51720, 2581504), (484352, 4697608),
   (369168, 842752), (318464, 1146384), (661024, 633856), (1682432, 1292832),
   (11941952, 2971136), (7165440, 13856320), (3716224, 2255360), (7498240, 4382336),
   (11560704, 3117568), (7311872, 14152960)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1), (2, 3), (5, 3),
   (6, 5), (95, 1)]

def vs : List (Nat × Nat) :=
  [(0, 1), (17, 1), (1, 16), (8, 1),
   (1, 9), (1, 94)]

/-- Products of generators whose channel parts form 6 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 9 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 9 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (33096, 196932)

/-- The 18 generators commute pairwise on the 24 qubits. -/
theorem commute (i : Nat) (hi : i < 18) (j : Nat) (hj : j < 18) :
    anti 24 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 9) (ht : t < 2 ^ 9)
    (h : prod gen 9 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 6 anticommuting pairs, so it needs 6 ebits. -/
theorem ebits (k : Nat) (hk : k < 6) (l : Nat) (hl : l < 6) :
    anti 18 (U k) (V l) = decide (k = l) ∧ anti 18 (U k) (U l) = false ∧
    anti 18 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 18) (h2 : e.2 < 2 ^ 18) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 18 → anti 24 e (gen i) = false) : 7 ≤ weight 18 e := by
  sorry

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 18 ∧ logical.2 < 2 ^ 18 ∧ weight 18 logical = 7 ∧
    (∀ i, i < 18 → anti 24 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 9 → t < 2 ^ 9 → prod gen 9 s t ≠ logical) := by
  sorry

end EaCodes.C18_6_7_6

/-! ### The code [[18,7,7;7]] -/

namespace EaCodes.C18_7_7_7

def gens : List Pauli :=
  [(486913, 233984), (758272, 64513), (489474, 534016), (9728, 482818),
   (2087940, 1025536), (3909120, 555524), (613896, 1716736), (1454592, 2583560),
   (7557648, 2984448), (13470208, 3856400), (29999648, 3343360), (12518400, 18007584),
   (1293888, 7077888), (1835008, 12303936), (27980928, 211968), (6241280, 16894080),
   (27937536, 7944704), (6633984, 26702080)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (6, 3), (5, 6),
   (23, 14), (25, 23), (34, 16)]

def vs : List (Nat × Nat) :=
  [(0, 2), (3, 0), (11, 1), (7, 9),
   (66, 8), (8, 74), (16, 50)]

/-- Products of generators whose channel parts form 7 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 9 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 9 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (196784, 280)

/-- The 18 generators commute pairwise on the 25 qubits. -/
theorem commute (i : Nat) (hi : i < 18) (j : Nat) (hj : j < 18) :
    anti 25 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 9) (ht : t < 2 ^ 9)
    (h : prod gen 9 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 7 anticommuting pairs, so it needs 7 ebits. -/
theorem ebits (k : Nat) (hk : k < 7) (l : Nat) (hl : l < 7) :
    anti 18 (U k) (V l) = decide (k = l) ∧ anti 18 (U k) (U l) = false ∧
    anti 18 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 18) (h2 : e.2 < 2 ^ 18) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 18 → anti 25 e (gen i) = false) : 7 ≤ weight 18 e := by
  sorry

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 18 ∧ logical.2 < 2 ^ 18 ∧ weight 18 logical = 7 ∧
    (∀ i, i < 18 → anti 25 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 9 → t < 2 ^ 9 → prod gen 9 s t ≠ logical) := by
  sorry

end EaCodes.C18_7_7_7

/-! ### The code [[18,8,7;8]] -/

namespace EaCodes.C18_8_7_8

def gens : List Pauli :=
  [(316417, 169472), (169472, 410113), (647170, 373248), (1421824, 283138),
   (380420, 1148928), (100352, 804356), (3243528, 1389568), (6108160, 805384),
   (255504, 2270208), (173056, 6373904), (8633888, 8126464), (17039360, 5750304),
   (8350784, 18288128), (3083776, 8938048), (60979840, 2013184), (13023232, 34914944),
   (48557312, 56037376), (52891648, 11271424)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 1), (1, 3), (12, 2),
   (2, 14), (37, 20), (20, 49), (184, 35)]

def vs : List (Nat × Nat) :=
  [(0, 1), (0, 5), (5, 0), (16, 0),
   (16, 16), (15, 70), (73, 15), (35, 155)]

/-- Products of generators whose channel parts form 8 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 9 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 9 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (131361, 465)

/-- The 18 generators commute pairwise on the 26 qubits. -/
theorem commute (i : Nat) (hi : i < 18) (j : Nat) (hj : j < 18) :
    anti 26 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 9) (ht : t < 2 ^ 9)
    (h : prod gen 9 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 8 anticommuting pairs, so it needs 8 ebits. -/
theorem ebits (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 8) :
    anti 18 (U k) (V l) = decide (k = l) ∧ anti 18 (U k) (U l) = false ∧
    anti 18 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 18) (h2 : e.2 < 2 ^ 18) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 18 → anti 26 e (gen i) = false) : 7 ≤ weight 18 e := by
  sorry

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 18 ∧ logical.2 < 2 ^ 18 ∧ weight 18 logical = 7 ∧
    (∀ i, i < 18 → anti 26 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 9 → t < 2 ^ 9 → prod gen 9 s t ≠ logical) := by
  sorry

end EaCodes.C18_8_7_8

/-! ### The code [[18,9,5;3]] -/

namespace EaCodes.C18_9_5_3

def gens : List Pauli :=
  [(292673, 214208), (214208, 471937), (585346, 62208), (1110784, 7554),
   (93572, 183232), (183232, 239172), (764872, 284352), (1332928, 523528),
   (293392, 888896), (364608, 1698384), (136800, 572032), (47744, 1748192)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (0, 2)]

def vs : List (Nat × Nat) :=
  [(0, 1), (17, 1), (16, 17)]

/-- Products of generators whose channel parts form 3 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 6 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 6 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (131117, 5)

/-- The 12 generators commute pairwise on the 21 qubits. -/
theorem commute (i : Nat) (hi : i < 12) (j : Nat) (hj : j < 12) :
    anti 21 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 6) (ht : t < 2 ^ 6)
    (h : prod gen 6 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 3 anticommuting pairs, so it needs 3 ebits. -/
theorem ebits (k : Nat) (hk : k < 3) (l : Nat) (hl : l < 3) :
    anti 18 (U k) (V l) = decide (k = l) ∧ anti 18 (U k) (U l) = false ∧
    anti 18 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 5 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 18) (h2 : e.2 < 2 ^ 18) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 12 → anti 21 e (gen i) = false) : 5 ≤ weight 18 e := by
  sorry

/-- An error on exactly 5 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 5. -/
theorem distance_attained : logical.1 < 2 ^ 18 ∧ logical.2 < 2 ^ 18 ∧ weight 18 logical = 5 ∧
    (∀ i, i < 12 → anti 21 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 6 → t < 2 ^ 6 → prod gen 6 s t ≠ logical) := by
  sorry

end EaCodes.C18_9_5_3
