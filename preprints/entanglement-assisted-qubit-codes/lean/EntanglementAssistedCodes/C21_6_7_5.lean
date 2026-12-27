import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[21,6,7;5]]. Qubits 0 to 20 go through the channel;
qubits 21 to 25 are the receiver's halves of 5 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000033202300301
  010000000033213003200
  001000000022302310030
  000100000000303032210
  000010000032033201030
  000001000030300122303
  000000100020021033032
  000000010001030023302
  000000001010120330023
  000000000113030200123
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C21_6_7_5

def gens : List Pauli :=
  [(3443713, 318464), (4512768, 1069057), (12741634, 416768), (31874048, 274434),
   (626692, 2677760), (580608, 6376452), (6901768, 15159296), (10964992, 21889032),
   (44721168, 6876160), (29944832, 37914640), (45388832, 7803904), (30872576, 37978144),
   (34291776, 12264448), (10167296, 57697344), (12986496, 56041472), (49750016, 61933696),
   (1152256, 58302464), (52011008, 63452416), (39071232, 5810176), (7907328, 36472320)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(836, 119), (148, 535), (259, 47), (322, 976),
   (69, 31), (560, 789), (164, 488), (56, 234),
   (522, 171), (776, 852), (193, 992)]
def czs : List Pauli :=
  [(119, 819), (535, 643), (47, 300), (976, 658),
   (31, 90), (789, 293), (488, 332), (234, 210),
   (171, 673), (852, 92), (992, 801)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 10 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(810, 852), (852, 126), (244, 535), (535, 739),
   (181, 488), (488, 349), (696, 789), (789, 429),
   (331, 976), (976, 667), (794, 171), (171, 945),
   (835, 47), (47, 876), (453, 31), (31, 474),
   (199, 992), (992, 807), (572, 234), (234, 726)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(318, 234), (915, 738), (845, 203), (221, 740),
   (693, 155), (363, 868), (711, 789), (698, 820),
   (492, 285), (882, 283), (317, 264)]
def czs' : List Pauli :=
  [(234, 468), (738, 369), (203, 902), (740, 569),
   (155, 558), (868, 527), (789, 466), (820, 398),
   (285, 241), (283, 617), (264, 53)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (2, 1), (3, 2),
   (19, 5)]
def vs : List (Nat × Nat) :=
  [(4, 0), (4, 4), (9, 5), (7, 13),
   (5, 22)]
/-- Products of generators whose channel parts form 5 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 10 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 10 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (1048769, 992)

theorem size : gens.length = 20 ∧ 21 + 5 - 20 = 6 := by decide +kernel
theorem small : allBelow 20 (fun i => decide ((gen i).1 < 2 ^ 26) &&
    decide ((gen i).2 < 2 ^ 26)) = true := by decide +kernel
theorem systematic : systematicB 10 gen = true := by decide +kernel
theorem columns : colsB 10 11 (fun i => tail 10 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 10
    (fun i => tail 11 (prod gen 10 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 10 11 (fun i => prod gen 10 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 26 20 gen = true := by decide +kernel
theorem ebits_check : pairsB 21 5 U V = true := by decide +kernel
theorem search : go 10 7 4 CX CZ 11 0 0 0 0 = true := by decide +kernel
theorem search' : go 10 7 4 CX' CZ' 11 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 26 20 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 10 (logical.1 % 2 ^ 10) (logical.2 % 2 ^ 10) ≠ logical) = true := by
  decide +kernel

/-- The 20 generators commute pairwise on the 26 qubits. -/
theorem commute (i : Nat) (hi : i < 20) (j : Nat) (hj : j < 20) :
    anti 26 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 10) (ht : t < 2 ^ 10)
    (h : prod gen 10 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 5 anticommuting pairs, so it needs 5 ebits. -/
theorem ebits (k : Nat) (hk : k < 5) (l : Nat) (hl : l < 5) :
    anti 21 (U k) (V l) = decide (k = l) ∧ anti 21 (U k) (U l) = false ∧
    anti 21 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 21) (h2 : e.2 < 2 ^ 21) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 20 → anti 26 e (gen i) = false) : 7 ≤ weight 21 e :=
  distance_of_check 21 5 10 11 7 4 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 21 ∧ logical.2 < 2 ^ 21 ∧ weight 21 logical = 7 ∧
    (∀ i, i < 20 → anti 26 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 10 → t < 2 ^ 10 → prod gen 10 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C21_6_7_5
