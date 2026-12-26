import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[27,7,12;14]]. Qubits 0 to 26 go through the channel;
qubits 27 to 40 are the receiver's halves of 14 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000000000002202321103
  010000000000000001231321330
  001000000000000003322031110
  000100000000000001231110110
  000010000000000000223131002
  000001000000000001202213122
  000000100000000000111123231
  000000010000000003311120102
  000000001000000002003313303
  000000000100000003222312331
  000000000010000000121011311
  000000000001000002332130033
  000000000000100002000230330
  000000000000010000011033210
  000000000000001002303023012
  000000000000000101023323021
  000000000000000010113332332
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C27_7_12_14

def gens : List Pauli :=
  [(228589569, 74842112), (74842112, 165019649), (465174530, 191627264), (191627264, 282460162),
   (734396420, 408813568), (408813568, 865599492), (1534722056, 806092800), (4027318272, 729153544),
   (686817296, 1952186368), (1952186368, 2628517904), (5129764896, 2125725696), (10715660288, 2406875168),
   (1186725952, 9458155520), (4089446400, 5192286272), (17737580672, 2353397760), (36713136128, 3984064640),
   (12179210496, 33381548032), (14054195200, 61476045056), (134475809280, 61131849728), (25698369536, 108261016064),
   (149247230976, 37195612160), (429111377920, 20784612352), (1087137122304, 4804444160), (301157187584, 631363471360),
   (24884809728, 201785999360), (45019693056, 315413893120), (1581400989696, 1014446948352), (825468387328, 1889837522944),
   (632208769024, 92154494976), (74974625792, 616432812032), (291331276800, 558395555840), (693687025664, 554424762368),
   (880795254784, 1447268712448), (1335599562752, 2131990740992)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(55595, 23429), (67195, 19135), (108244, 36382), (12015, 117557),
   (6392, 103203), (51179, 129239), (67095, 123744), (8429, 79682),
   (58412, 105058), (116464, 84401)]
def czs : List Pauli :=
  [(23429, 33454), (19135, 85188), (36382, 75978), (117557, 124378),
   (103203, 101339), (129239, 81724), (123744, 58743), (79682, 71599),
   (105058, 97870), (84401, 36673)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 17 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(1209, 97), (97, 1240), (2519, 224), (224, 2359),
   (4635, 750), (750, 4341), (8313, 379), (379, 8450),
   (16934, 882), (882, 16724), (33734, 401), (401, 33367),
   (65869, 569), (569, 66420), (896, 197), (197, 837),
   (462, 553), (553, 999), (29, 171), (171, 182),
   (463, 372), (372, 187), (77, 371), (371, 318),
   (1000, 69), (69, 941), (425, 726), (726, 895),
   (408, 924), (924, 516), (741, 225), (225, 516),
   (691, 96), (96, 723)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(79270, 39913), (77610, 10780), (64502, 29828), (15361, 17228),
   (77431, 27768), (16198, 102239), (74229, 113823), (71429, 58022),
   (14810, 19512), (127456, 24916)]
def czs' : List Pauli :=
  [(39913, 110159), (10780, 66870), (29828, 36722), (17228, 32589),
   (27768, 82447), (102239, 110617), (113823, 40298), (58022, 128419),
   (19512, 30178), (24916, 102580)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1), (4, 3), (8, 4),
   (12, 8), (50, 0), (0, 50), (138, 23),
   (23, 157), (648, 394), (1332, 382), (1098, 1332),
   (2907, 1283), (14114, 6694)]
def vs : List (Nat × Nat) :=
  [(0, 1), (1, 2), (3, 7), (23, 6),
   (14, 21), (1, 75), (74, 1), (341, 102),
   (307, 341), (394, 770), (4234, 318), (318, 4532),
   (1283, 3672), (6694, 11524)]
/-- Products of generators whose channel parts form 14 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 17 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 17 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (50382017, 44320)

theorem size : gens.length = 34 ∧ 27 + 14 - 34 = 7 := by decide +kernel
theorem small : allBelow 34 (fun i => decide ((gen i).1 < 2 ^ 41) &&
    decide ((gen i).2 < 2 ^ 41)) = true := by decide +kernel
theorem systematic : systematicB 17 gen = true := by decide +kernel
theorem columns : colsB 17 10 (fun i => tail 17 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 17
    (fun i => tail 10 (prod gen 17 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 17 10 (fun i => prod gen 17 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 41 34 gen = true := by decide +kernel
theorem ebits_check : pairsB 27 14 U V = true := by decide +kernel
theorem search : go 17 12 6 CX CZ 10 0 0 0 0 = true := by decide +kernel
theorem search' : go 17 12 6 CX' CZ' 10 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 41 34 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 17 (logical.1 % 2 ^ 17) (logical.2 % 2 ^ 17) ≠ logical) = true := by
  decide +kernel

/-- The 34 generators commute pairwise on the 41 qubits. -/
theorem commute (i : Nat) (hi : i < 34) (j : Nat) (hj : j < 34) :
    anti 41 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 17) (ht : t < 2 ^ 17)
    (h : prod gen 17 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 14 anticommuting pairs, so it needs 14 ebits. -/
theorem ebits (k : Nat) (hk : k < 14) (l : Nat) (hl : l < 14) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 12 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 34 → anti 41 e (gen i) = false) : 12 ≤ weight 27 e :=
  distance_of_check 27 14 17 10 12 6 6 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 12 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 12. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 12 ∧
    (∀ i, i < 34 → anti 41 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 17 → t < 2 ^ 17 → prod gen 17 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C27_7_12_14
