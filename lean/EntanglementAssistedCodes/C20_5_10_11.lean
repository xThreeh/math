import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[20,5,10;11]]. Qubits 0 to 19 go through the channel;
qubits 20 to 30 are the receiver's halves of 11 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  10000000000001323112
  01000000000000220303
  00100000000002012232
  00010000000000311312
  00001000000001011001
  00000100000001023321
  00000010000001232011
  00000001000000221121
  00000000100003132021
  00000000010002320332
  00000000001002113131
  00000000000102310203
  00000000000011131330
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C20_5_10_11

def gens : List Pauli :=
  [(1531905, 638976), (3784704, 958465), (655362, 1753088), (1753088, 2146306),
   (5537796, 4136960), (9379840, 1810436), (1556488, 5914624), (6963200, 15564808),
   (25796624, 1048576), (47185920, 2727952), (12263456, 22511616), (12025856, 65839136),
   (111976512, 39960576), (61980672, 100491328), (231407744, 121946112), (100974592, 181387392),
   (507044096, 195403776), (193306624, 377307392), (575029760, 249487360), (1331617792, 229155328),
   (540001280, 198516736), (1220878336, 178971648), (511232000, 625631232), (669671424, 2076354560),
   (1386737664, 51806208), (1673953280, 304181248)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(7797, 3844), (5570, 2763), (3775, 5091), (4572, 1381),
   (3205, 6702), (489, 6052), (2045, 2575)]
def czs : List Pauli :=
  [(3844, 4465), (2763, 7945), (5091, 7516), (1381, 5305),
   (6702, 5803), (6052, 5709), (2575, 3570)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 13 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(191, 79), (79, 240), (268, 55), (55, 315),
   (529, 91), (91, 586), (1094, 87), (87, 1041),
   (2082, 110), (110, 2124), (4139, 15), (15, 4132),
   (127, 127), (127, 0), (11, 109), (109, 102),
   (41, 82), (82, 123), (116, 39), (39, 83),
   (47, 42), (42, 5), (60, 105), (105, 85),
   (50, 10), (10, 56)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(3850, 2799), (902, 6015), (3248, 763), (4374, 7413),
   (6923, 334), (4515, 3794), (2965, 2525)]
def czs' : List Pauli :=
  [(2799, 1509), (6015, 5369), (763, 3659), (7413, 3555),
   (334, 6725), (3794, 8049), (2525, 584)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (1, 1), (6, 2), (2, 4),
   (16, 4), (4, 20), (99, 56), (193, 79),
   (480, 201), (607, 225), (225, 702)]
def vs : List (Nat × Nat) :=
  [(2, 0), (1, 2), (11, 0), (13, 9),
   (43, 5), (46, 43), (56, 91), (79, 142),
   (201, 297), (2392, 247), (3056, 2489)]
/-- Products of generators whose channel parts form 11 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 13 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 13 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (789531, 528473)

theorem size : gens.length = 26 ∧ 20 + 11 - 26 = 5 := by decide +kernel
theorem small : allBelow 26 (fun i => decide ((gen i).1 < 2 ^ 31) &&
    decide ((gen i).2 < 2 ^ 31)) = true := by decide +kernel
theorem systematic : systematicB 13 gen = true := by decide +kernel
theorem columns : colsB 13 7 (fun i => tail 13 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 13
    (fun i => tail 7 (prod gen 13 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 13 7 (fun i => prod gen 13 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 31 26 gen = true := by decide +kernel
theorem ebits_check : pairsB 20 11 U V = true := by decide +kernel
theorem search : go 13 10 5 CX CZ 7 0 0 0 0 = true := by decide +kernel
theorem search' : go 13 10 5 CX' CZ' 7 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 31 26 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 13 (logical.1 % 2 ^ 13) (logical.2 % 2 ^ 13) ≠ logical) = true := by
  decide +kernel

/-- The 26 generators commute pairwise on the 31 qubits. -/
theorem commute (i : Nat) (hi : i < 26) (j : Nat) (hj : j < 26) :
    anti 31 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 13) (ht : t < 2 ^ 13)
    (h : prod gen 13 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 11 anticommuting pairs, so it needs 11 ebits. -/
theorem ebits (k : Nat) (hk : k < 11) (l : Nat) (hl : l < 11) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 10 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 26 → anti 31 e (gen i) = false) : 10 ≤ weight 20 e :=
  distance_of_check 20 11 13 7 10 5 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 10 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 10. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 10 ∧
    (∀ i, i < 26 → anti 31 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 13 → t < 2 ^ 13 → prod gen 13 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C20_5_10_11
