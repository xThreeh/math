import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[20,5,11;13]]. Qubits 0 to 19 go through the channel;
qubits 20 to 32 are the receiver's halves of 13 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  10000000000000022110
  01000000000000221011
  00100000000000212312
  00010000000000121120
  00001000000000131301
  00000100000000132023
  00000010000000312303
  00000001000000122000
  00000000100000232311
  00000000010000222210
  00000000001000122032
  00000000000100102223
  00000000000010012323
  00000000000001031113
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C20_5_11_13

def gens : List Pauli :=
  [(1441793, 98304), (98304, 1540097), (3997698, 1097728), (1097728, 2998274),
   (6717444, 2834432), (15417344, 901124), (3358728, 6586368), (2392064, 9945096),
   (17547280, 15892480), (36864000, 7946256), (110673952, 9273344), (256737280, 13975584),
   (14336064, 32194560), (11223040, 57770048), (524304512, 50429952), (700547072, 33669248),
   (41844992, 128172032), (65257472, 182272256), (1158939136, 125026304), (2385756160, 178766336),
   (4812194816, 115179520), (731742208, 4450796544), (89671680, 502202368), (518979584, 930564096),
   (1048219648, 1348403200), (1272905728, 4037382144), (8518606848, 3844636672), (3043524608, 6896951296)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(4030, 838), (5839, 10171), (16383, 8165), (10761, 6996),
   (15151, 7208), (1302, 15460)]
def czs : List Pauli :=
  [(838, 3320), (10171, 12660), (8165, 8218), (6996, 12637),
   (7208, 9991), (15460, 14706)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 14 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(82, 31), (31, 77), (136, 47), (47, 167),
   (316, 21), (21, 297), (564, 1), (1, 565),
   (1055, 61), (61, 1058), (2073, 36), (36, 2109),
   (4105, 12), (12, 4101), (8208, 10), (10, 8218),
   (62, 6), (6, 56), (23, 36), (36, 51),
   (8, 18), (18, 26), (57, 10), (10, 51),
   (14, 35), (35, 45), (38, 58), (58, 28)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(6767, 4127), (3730, 15747), (12395, 887), (13733, 10451),
   (12200, 9237), (6974, 12850)]
def czs' : List Pauli :=
  [(4127, 2672), (15747, 13073), (887, 13084), (10451, 7542),
   (9237, 3005), (12850, 10508)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1), (6, 3), (5, 6),
   (25, 8), (8, 17), (47, 31), (48, 47),
   (132, 109), (109, 233), (819, 14), (14, 829),
   (1500, 86)]
def vs : List (Nat × Nat) :=
  [(0, 1), (1, 2), (11, 3), (3, 8),
   (75, 12), (71, 75), (258, 94), (94, 348),
   (2351, 275), (2232, 2370), (6622, 438), (7003, 6608),
   (86, 1418)]
/-- Products of generators whose channel parts form 13 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 14 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 14 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (525590, 15460)

theorem size : gens.length = 28 ∧ 20 + 13 - 28 = 5 := by decide +kernel
theorem small : allBelow 28 (fun i => decide ((gen i).1 < 2 ^ 33) &&
    decide ((gen i).2 < 2 ^ 33)) = true := by decide +kernel
theorem systematic : systematicB 14 gen = true := by decide +kernel
theorem columns : colsB 14 6 (fun i => tail 14 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 14
    (fun i => tail 6 (prod gen 14 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 14 6 (fun i => prod gen 14 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 33 28 gen = true := by decide +kernel
theorem ebits_check : pairsB 20 13 U V = true := by decide +kernel
theorem search : go 14 11 4 CX CZ 6 0 0 0 0 = true := by decide +kernel
theorem search' : go 14 11 7 CX' CZ' 6 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 33 28 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 14 (logical.1 % 2 ^ 14) (logical.2 % 2 ^ 14) ≠ logical) = true := by
  decide +kernel

/-- The 28 generators commute pairwise on the 33 qubits. -/
theorem commute (i : Nat) (hi : i < 28) (j : Nat) (hj : j < 28) :
    anti 33 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 14) (ht : t < 2 ^ 14)
    (h : prod gen 14 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 13 anticommuting pairs, so it needs 13 ebits. -/
theorem ebits (k : Nat) (hk : k < 13) (l : Nat) (hl : l < 13) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 11 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 28 → anti 33 e (gen i) = false) : 11 ≤ weight 20 e :=
  distance_of_check 20 13 14 6 11 4 7 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 11 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 11. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 11 ∧
    (∀ i, i < 28 → anti 33 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 14 → t < 2 ^ 14 → prod gen 14 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C20_5_11_13
