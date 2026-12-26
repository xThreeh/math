import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[21,7,8;8]]. Qubits 0 to 20 go through the channel;
qubits 21 to 28 are the receiver's halves of 8 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000002013120001
  010000000001012321311
  001000000002113000311
  000100000001310211300
  000010000001200310012
  000001000002311010212
  000000100000311011002
  000000010003100021201
  000000001003310221211
  000000000100003311112
  000000000010102121312
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C21_7_8_8

def gens : List Pauli :=
  [(3203073, 83968), (83968, 3254273), (6203394, 2473984), (2473984, 8087554),
   (10252292, 280576), (17057792, 1587204), (52901896, 6590464), (98865152, 4433928),
   (6916112, 13668352), (13668352, 28907536), (6909984, 87300096), (20191232, 48064544),
   (172191808, 15732736), (351277056, 28532800), (110237824, 354748416), (35981312, 179769472),
   (41564416, 361076736), (92641280, 192913664), (472891904, 410042368), (242270208, 274661888),
   (355374080, 408240128), (534069248, 276550656)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(63, 421), (1172, 376), (367, 0), (1122, 1543),
   (1289, 794), (2043, 1411), (1994, 0), (928, 1454),
   (1846, 0), (2039, 1648)]
def czs : List Pauli :=
  [(421, 410), (376, 1516), (0, 367), (1543, 613),
   (794, 1555), (1411, 632), (0, 1994), (1454, 1550),
   (0, 1846), (1648, 391)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 11 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(1120, 940), (940, 1996), (297, 580), (580, 877),
   (1003, 134), (134, 877), (207, 717), (717, 514),
   (108, 593), (593, 573), (686, 498), (498, 860),
   (442, 742), (742, 860), (342, 524), (524, 858),
   (212, 841), (841, 925), (59, 764), (764, 711),
   (255, 866), (866, 925)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(1814, 280), (648, 1124), (1911, 719), (1527, 905),
   (1520, 560), (22, 1633), (743, 1914), (1793, 621),
   (1511, 1313), (2047, 2011)]
def czs' : List Pauli :=
  [(280, 1550), (1124, 1772), (719, 1464), (905, 1662),
   (560, 1984), (1633, 1655), (1914, 1437), (621, 1388),
   (1313, 198), (2011, 36)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 1), (4, 0), (0, 4),
   (8, 6), (6, 14), (89, 7), (7, 94)]
def vs : List (Nat × Nat) :=
  [(0, 1), (1, 3), (18, 2), (20, 18),
   (18, 37), (55, 18), (9, 160), (169, 9)]
/-- Products of generators whose channel parts form 8 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 11 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 11 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (526134, 0)

theorem size : gens.length = 22 ∧ 21 + 8 - 22 = 7 := by decide +kernel
theorem small : allBelow 22 (fun i => decide ((gen i).1 < 2 ^ 29) &&
    decide ((gen i).2 < 2 ^ 29)) = true := by decide +kernel
theorem systematic : systematicB 11 gen = true := by decide +kernel
theorem columns : colsB 11 10 (fun i => tail 11 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 11
    (fun i => tail 10 (prod gen 11 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 11 10 (fun i => prod gen 11 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 29 22 gen = true := by decide +kernel
theorem ebits_check : pairsB 21 8 U V = true := by decide +kernel
theorem search : go 11 8 4 CX CZ 10 0 0 0 0 = true := by decide +kernel
theorem search' : go 11 8 4 CX' CZ' 10 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 29 22 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 11 (logical.1 % 2 ^ 11) (logical.2 % 2 ^ 11) ≠ logical) = true := by
  decide +kernel

/-- The 22 generators commute pairwise on the 29 qubits. -/
theorem commute (i : Nat) (hi : i < 22) (j : Nat) (hj : j < 22) :
    anti 29 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 11) (ht : t < 2 ^ 11)
    (h : prod gen 11 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 8 anticommuting pairs, so it needs 8 ebits. -/
theorem ebits (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 8) :
    anti 21 (U k) (V l) = decide (k = l) ∧ anti 21 (U k) (U l) = false ∧
    anti 21 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 8 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 21) (h2 : e.2 < 2 ^ 21) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 22 → anti 29 e (gen i) = false) : 8 ≤ weight 21 e :=
  distance_of_check 21 8 11 10 8 4 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 8 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 8. -/
theorem distance_attained : logical.1 < 2 ^ 21 ∧ logical.2 < 2 ^ 21 ∧ weight 21 logical = 8 ∧
    (∀ i, i < 22 → anti 29 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 11 → t < 2 ^ 11 → prod gen 11 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C21_7_8_8
