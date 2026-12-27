import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[22,10,8;10]]. Qubits 0 to 21 go through the channel;
qubits 22 to 31 are the receiver's halves of 10 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000000022233112121
  0100000000021211322312
  0010000000023222121131
  0001000000013212231122
  0000100000031121212322
  0000010000012323221121
  0000001000012312321212
  0000000100012211232213
  0000000010021121223213
  0000000001021132113222
  0000000000132122112231
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C22_10_8_10

def gens : List Pauli :=
  [(7061505, 1374208), (9762816, 4143105), (1691650, 11479040), (3090432, 7796738),
   (24973316, 1243136), (43186176, 3139588), (5134344, 45330432), (11776000, 25028616),
   (67811344, 45959168), (138233856, 24637456), (2926624, 135524352), (1306624, 71260192),
   (269838400, 36417536), (539734016, 20895808), (87214208, 581906432), (170864640, 291371136),
   (1412739328, 573523968), (2821670912, 287045888), (273117696, 2856110080), (549242880, 1429977600),
   (1412639744, 2686244864), (2820462592, 1345319936)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(1007, 1815), (2035, 1261), (1951, 239), (1534, 1845),
   (2014, 1645), (1981, 506), (1911, 494), (1279, 1939),
   (2029, 2002), (1019, 1597), (1663, 986)]
def czs : List Pauli :=
  [(1815, 1272), (1261, 798), (239, 1904), (1845, 715),
   (1645, 435), (506, 1607), (494, 1689), (1939, 876),
   (2002, 63), (1597, 1478), (986, 1445)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 11 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(1001, 1552), (1552, 1529), (883, 44), (44, 863),
   (1948, 104), (104, 2036), (1246, 1537), (1537, 735),
   (1438, 37), (37, 1467), (1933, 194), (194, 1871),
   (1651, 200), (200, 1723), (1150, 784), (784, 1902),
   (941, 274), (274, 703), (995, 1029), (1029, 2022),
   (1143, 386), (386, 1525)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(1403, 536), (1018, 1312), (1966, 530), (507, 70),
   (1375, 385), (2005, 22), (1711, 100), (1885, 1120),
   (1719, 1408), (1006, 137), (1781, 521)]
def czs' : List Pauli :=
  [(536, 1891), (1312, 1754), (530, 1468), (70, 445),
   (385, 1246), (22, 1987), (100, 1739), (1120, 829),
   (1408, 823), (137, 871), (521, 1276)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (5, 0), (0, 5),
   (25, 0), (0, 25), (75, 0), (0, 75),
   (460, 0), (0, 460)]
def vs : List (Nat × Nat) :=
  [(0, 2), (2, 0), (0, 11), (11, 0),
   (0, 32), (32, 0), (0, 149), (149, 0),
   (0, 756), (756, 0)]
/-- Products of generators whose channel parts form 10 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 11 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 11 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (2621842, 1032)

theorem size : gens.length = 22 ∧ 22 + 10 - 22 = 10 := by decide +kernel
theorem small : allBelow 22 (fun i => decide ((gen i).1 < 2 ^ 32) &&
    decide ((gen i).2 < 2 ^ 32)) = true := by decide +kernel
theorem systematic : systematicB 11 gen = true := by decide +kernel
theorem columns : colsB 11 11 (fun i => tail 11 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 11
    (fun i => tail 11 (prod gen 11 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 11 11 (fun i => prod gen 11 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 32 22 gen = true := by decide +kernel
theorem ebits_check : pairsB 22 10 U V = true := by decide +kernel
theorem search : go 11 8 4 CX CZ 11 0 0 0 0 = true := by decide +kernel
theorem search' : go 11 8 4 CX' CZ' 11 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 32 22 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 11 (logical.1 % 2 ^ 11) (logical.2 % 2 ^ 11) ≠ logical) = true := by
  decide +kernel

/-- The 22 generators commute pairwise on the 32 qubits. -/
theorem commute (i : Nat) (hi : i < 22) (j : Nat) (hj : j < 22) :
    anti 32 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 11) (ht : t < 2 ^ 11)
    (h : prod gen 11 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 10 anticommuting pairs, so it needs 10 ebits. -/
theorem ebits (k : Nat) (hk : k < 10) (l : Nat) (hl : l < 10) :
    anti 22 (U k) (V l) = decide (k = l) ∧ anti 22 (U k) (U l) = false ∧
    anti 22 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 8 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 22) (h2 : e.2 < 2 ^ 22) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 22 → anti 32 e (gen i) = false) : 8 ≤ weight 22 e :=
  distance_of_check 22 10 11 11 8 4 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 8 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 8. -/
theorem distance_attained : logical.1 < 2 ^ 22 ∧ logical.2 < 2 ^ 22 ∧ weight 22 logical = 8 ∧
    (∀ i, i < 22 → anti 32 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 11 → t < 2 ^ 11 → prod gen 11 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C22_10_8_10
