import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[20,5,9;9]]. Qubits 0 to 19 go through the channel;
qubits 20 to 28 are the receiver's halves of 9 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  10000000000033311223
  01000000000021033223
  00100000000033222031
  00010000000003332212
  00001000000021321010
  00000100000001213102
  00000010000013223313
  00000001000010012321
  00000000100022333131
  00000000010022210333
  00000000001031132332
  00000000000132100211
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C20_5_9_9

def gens : List Pauli :=
  [(1699841, 946176), (946176, 1540097), (2727938, 1019904), (5214208, 405506),
   (3944452, 5632000), (1437696, 2736132), (8708104, 778240), (17555456, 983048),
   (2449424, 10539008), (14733312, 31830032), (66297888, 28917760), (119095296, 23781408),
   (27209792, 44818432), (36429824, 99930176), (193630336, 40304640), (82247680, 206409856),
   (397394176, 177598464), (240513024, 496644352), (348029440, 421425152), (442396672, 142668288),
   (16184320, 171937792), (186617856, 208233472), (382490624, 75640832), (31600640, 395208704)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(978, 3863), (3890, 2893), (3684, 893), (757, 1374),
   (1181, 1518), (2347, 3787), (2267, 1927), (3500, 1643)]
def czs : List Pauli :=
  [(3863, 3269), (2893, 1151), (893, 3353), (1374, 1963),
   (1518, 371), (3787, 2016), (1927, 3932), (1643, 3015)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 12 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(404, 57), (57, 429), (679, 225), (225, 582),
   (1148, 216), (216, 1188), (2129, 15), (15, 2142),
   (94, 24), (24, 70), (205, 26), (26, 215),
   (241, 27), (27, 234), (82, 138), (138, 216),
   (193, 39), (39, 230), (97, 141), (141, 236),
   (100, 82), (82, 54), (21, 35), (35, 54)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(33, 2891), (3450, 3560), (3903, 776), (713, 765),
   (3240, 1141), (3909, 2307), (1018, 1030), (997, 646)]
def czs' : List Pauli :=
  [(2891, 2922), (3560, 146), (776, 3127), (765, 52),
   (1141, 2269), (2307, 1606), (1030, 2044), (646, 355)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (0, 2), (8, 0),
   (0, 8), (38, 24), (62, 38), (243, 29),
   (327, 213)]
def vs : List (Nat × Nat) :=
  [(0, 1), (1, 4), (7, 1), (19, 4),
   (31, 19), (91, 8), (46, 75), (29, 238),
   (213, 402)]
/-- Products of generators whose channel parts form 9 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 12 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 12 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (265904, 527424)

theorem size : gens.length = 24 ∧ 20 + 9 - 24 = 5 := by decide +kernel
theorem small : allBelow 24 (fun i => decide ((gen i).1 < 2 ^ 29) &&
    decide ((gen i).2 < 2 ^ 29)) = true := by decide +kernel
theorem systematic : systematicB 12 gen = true := by decide +kernel
theorem columns : colsB 12 8 (fun i => tail 12 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 12
    (fun i => tail 8 (prod gen 12 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 12 8 (fun i => prod gen 12 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 29 24 gen = true := by decide +kernel
theorem ebits_check : pairsB 20 9 U V = true := by decide +kernel
theorem search : go 12 9 4 CX CZ 8 0 0 0 0 = true := by decide +kernel
theorem search' : go 12 9 5 CX' CZ' 8 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 29 24 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 12 (logical.1 % 2 ^ 12) (logical.2 % 2 ^ 12) ≠ logical) = true := by
  decide +kernel

/-- The 24 generators commute pairwise on the 29 qubits. -/
theorem commute (i : Nat) (hi : i < 24) (j : Nat) (hj : j < 24) :
    anti 29 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 12) (ht : t < 2 ^ 12)
    (h : prod gen 12 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 9 anticommuting pairs, so it needs 9 ebits. -/
theorem ebits (k : Nat) (hk : k < 9) (l : Nat) (hl : l < 9) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 9 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 24 → anti 29 e (gen i) = false) : 9 ≤ weight 20 e :=
  distance_of_check 20 9 12 8 9 4 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 9 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 9. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 9 ∧
    (∀ i, i < 24 → anti 29 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 12 → t < 2 ^ 12 → prod gen 12 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C20_5_9_9
