import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[27,8,13;17]]. Qubits 0 to 26 go through the channel;
qubits 27 to 43 are the receiver's halves of 17 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000000000000320001201
  010000000000000000131101211
  001000000000000000200230011
  000100000000000000020312100
  000010000000000000201103020
  000001000000000000101211113
  000000100000000000011022003
  000000010000000000103200102
  000000001000000000120113111
  000000000100000000112011131
  000000000010000000132010020
  000000000001000000002021310
  000000000000100000010100232
  000000000000010000111110312
  000000000000001000111132101
  000000000000000100013121111
  000000000000000010211311011
  000000000000000001311111120
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C27_8_13_17

def gens : List Pauli :=
  [(209977345, 17563648), (285999104, 92798977), (247201794, 285736960), (17301504, 263454722),
   (910163972, 140771328), (274989056, 1042546692), (1767899144, 547880960), (816316416, 1103626248),
   (3635413008, 1652817920), (6082002944, 573833232), (3889430560, 4766826496), (471859200, 4092854304),
   (10806100032, 3435134976), (24909971456, 7933001792), (6326321280, 23021486080), (3559915520, 11628970112),
   (51269337344, 19470483456), (17591435264, 51529908480), (125624386048, 13053722624), (27951890432, 132034331136),
   (217437701120, 23120576512), (293703516160, 80569697280), (12138317824, 378381795328), (124576071680, 241907533824),
   (587775610880, 458605199360), (1141639217152, 307176673280), (2263237795840, 92157247488), (79138127872, 2313082904576),
   (480994148352, 1106235097088), (150739091456, 590251573248), (6367150112768, 3888024387584), (16412551675904, 3301351915520),
   (2576963141632, 5577554264064), (490299719680, 11578273234944), (14202550747136, 9348567007232), (10057505046528, 14885886492672)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(92086, 196629), (258889, 1291), (224882, 36480), (192950, 65708),
   (241512, 51268), (248427, 16728), (185259, 14339), (240950, 136720),
   (127879, 12512)]
def czs : List Pauli :=
  [(196629, 157603), (1291, 259650), (36480, 254194), (65708, 258330),
   (51268, 223020), (16728, 232243), (14339, 191400), (136720, 113446),
   (12512, 115559)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 18 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(615, 448), (448, 935), (1130, 483), (483, 1417),
   (2420, 429), (429, 2265), (4348, 62), (62, 4290),
   (8279, 282), (282, 8525), (16403, 250), (250, 16617),
   (33157, 18), (18, 33175), (65846, 312), (312, 65550),
   (131522, 69), (69, 131463), (243, 428), (428, 351),
   (228, 495), (495, 267), (133, 121), (121, 252),
   (269, 303), (303, 34), (13, 370), (370, 383),
   (300, 254), (254, 466), (310, 166), (166, 400),
   (195, 486), (486, 293), (315, 150), (150, 429)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(206711, 7430), (30665, 259194), (207825, 251660), (143030, 24252),
   (59972, 157944), (210977, 130734), (27196, 93475), (182639, 247335),
   (255827, 79511)]
def czs' : List Pauli :=
  [(7430, 211569), (259194, 230323), (251660, 64733), (24252, 159754),
   (157944, 164540), (130734, 181903), (93475, 67359), (247335, 69448),
   (79511, 184772)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (4, 3), (14, 4),
   (24, 8), (8, 16), (89, 44), (44, 117),
   (498, 14), (1009, 192), (1847, 244), (244, 1987),
   (7061, 2557), (2557, 4712), (8661, 891), (53578, 31055),
   (43013, 53578)]
def vs : List (Nat × Nat) :=
  [(0, 2), (3, 0), (3, 7), (4, 10),
   (5, 44), (49, 13), (19, 166), (181, 19),
   (14, 508), (192, 817), (750, 2668), (2178, 750),
   (1887, 16695), (18024, 1887), (891, 8878), (91139, 220),
   (220, 91359)]
/-- Products of generators whose channel parts form 17 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 18 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 18 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (84090924, 2275)

theorem size : gens.length = 36 ∧ 27 + 17 - 36 = 8 := by decide +kernel
theorem small : allBelow 36 (fun i => decide ((gen i).1 < 2 ^ 44) &&
    decide ((gen i).2 < 2 ^ 44)) = true := by decide +kernel
theorem systematic : systematicB 18 gen = true := by decide +kernel
theorem columns : colsB 18 9 (fun i => tail 18 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 18
    (fun i => tail 9 (prod gen 18 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 18 9 (fun i => prod gen 18 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 44 36 gen = true := by decide +kernel
theorem ebits_check : pairsB 27 17 U V = true := by decide +kernel
theorem search : go 18 13 6 CX CZ 9 0 0 0 0 = true := by decide +kernel
theorem search' : go 18 13 7 CX' CZ' 9 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 44 36 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 18 (logical.1 % 2 ^ 18) (logical.2 % 2 ^ 18) ≠ logical) = true := by
  decide +kernel

/-- The 36 generators commute pairwise on the 44 qubits. -/
theorem commute (i : Nat) (hi : i < 36) (j : Nat) (hj : j < 36) :
    anti 44 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 18) (ht : t < 2 ^ 18)
    (h : prod gen 18 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 17 anticommuting pairs, so it needs 17 ebits. -/
theorem ebits (k : Nat) (hk : k < 17) (l : Nat) (hl : l < 17) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 13 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 36 → anti 44 e (gen i) = false) : 13 ≤ weight 27 e :=
  distance_of_check 27 17 18 9 13 6 7 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 13 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 13. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 13 ∧
    (∀ i, i < 36 → anti 44 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 18 → t < 2 ^ 18 → prod gen 18 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C27_8_13_17
