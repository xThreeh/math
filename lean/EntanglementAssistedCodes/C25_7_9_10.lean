import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[25,7,9;10]]. Qubits 0 to 24 go through the channel;
qubits 25 to 34 are the receiver's halves of 10 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000000000023310232300
  0100000000000033321123033
  0010000000000030113021120
  0001000000000032302301031
  0000100000000001301131111
  0000010000000003230232032
  0000001000000012221210233
  0000000100000022220102233
  0000000010000003132003032
  0000000001000000200333031
  0000000000100021110001200
  0000000000010020221213113
  0000000000001021210103110
  0000000000000103113002100
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C25_7_9_10

def gens : List Pauli :=
  [(39026689, 7979008), (7979008, 36323329), (95272962, 62111744), (196329472, 35520514),
   (40321028, 177487872), (43270144, 83034116), (329859080, 9289728), (546160640, 52723720),
   (33390608, 739311616), (1114112, 434929680), (1553104928, 968589312), (633044992, 1697185824),
   (3348381760, 1909161984), (1238073344, 2724184128), (7407665280, 2883829760), (11272437760, 376160384),
   (3433267456, 10664443904), (1202094080, 7097090304), (3115844096, 13870104576), (515440640, 11391795712),
   (25772131328, 15909011456), (15036596224, 28662023168), (2616461312, 2871738368), (2938847232, 350177280),
   (18134765568, 17551147008), (17685364736, 1053544448), (7822876672, 34026586112), (29530292224, 26212507648)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(7361, 7311), (5336, 8683), (16356, 6907), (15559, 2530),
   (2394, 8460), (6387, 2665), (2118, 567), (9405, 15267),
   (15572, 1217), (6164, 1006), (824, 2530)]
def czs : List Pauli :=
  [(7311, 78), (8683, 13619), (6907, 9503), (2530, 13605),
   (8460, 10326), (2665, 4762), (567, 2673), (15267, 7966),
   (1217, 14357), (1006, 7162), (2530, 2778)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 14 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(3867, 831), (831, 3108), (4618, 910), (910, 4484),
   (10017, 335), (335, 9838), (1719, 39), (39, 1680),
   (1904, 969), (969, 1209), (1325, 510), (510, 1235),
   (100, 507), (507, 415), (1300, 893), (893, 1641),
   (1122, 325), (325, 1319), (851, 1890), (1890, 1073),
   (1018, 1328), (1328, 1738), (1416, 1508), (1508, 108),
   (999, 1188), (1188, 1859), (865, 1023), (1023, 158)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(5104, 8669), (13668, 8815), (10567, 14767), (11476, 8439),
   (8824, 9441), (2965, 16105), (7332, 11252), (9338, 14450),
   (4418, 12279), (5260, 8851), (6077, 7680)]
def czs' : List Pauli :=
  [(8669, 12845), (8815, 5899), (14767, 4328), (8439, 3107),
   (9441, 1689), (16105, 13692), (11252, 14160), (14450, 7176),
   (12279, 16053), (8851, 13855), (7680, 2493)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 1), (1, 3), (9, 0),
   (0, 9), (62, 23), (123, 43), (201, 116),
   (116, 189), (1289, 440)]
def vs : List (Nat × Nat) :=
  [(0, 1), (1, 4), (5, 1), (5, 17),
   (20, 5), (23, 41), (43, 80), (3, 326),
   (325, 3), (440, 1201)]
/-- Products of generators whose channel parts form 10 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 14 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 14 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (25172780, 2572)

theorem size : gens.length = 28 ∧ 25 + 10 - 28 = 7 := by decide +kernel
theorem small : allBelow 28 (fun i => decide ((gen i).1 < 2 ^ 35) &&
    decide ((gen i).2 < 2 ^ 35)) = true := by decide +kernel
theorem systematic : systematicB 14 gen = true := by decide +kernel
theorem columns : colsB 14 11 (fun i => tail 14 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 14
    (fun i => tail 11 (prod gen 14 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 14 11 (fun i => prod gen 14 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 35 28 gen = true := by decide +kernel
theorem ebits_check : pairsB 25 10 U V = true := by decide +kernel
theorem search : go 14 9 4 CX CZ 11 0 0 0 0 = true := by decide +kernel
theorem search' : go 14 9 5 CX' CZ' 11 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 35 28 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 14 (logical.1 % 2 ^ 14) (logical.2 % 2 ^ 14) ≠ logical) = true := by
  decide +kernel

/-- The 28 generators commute pairwise on the 35 qubits. -/
theorem commute (i : Nat) (hi : i < 28) (j : Nat) (hj : j < 28) :
    anti 35 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 14) (ht : t < 2 ^ 14)
    (h : prod gen 14 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 10 anticommuting pairs, so it needs 10 ebits. -/
theorem ebits (k : Nat) (hk : k < 10) (l : Nat) (hl : l < 10) :
    anti 25 (U k) (V l) = decide (k = l) ∧ anti 25 (U k) (U l) = false ∧
    anti 25 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 9 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 25) (h2 : e.2 < 2 ^ 25) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 28 → anti 35 e (gen i) = false) : 9 ≤ weight 25 e :=
  distance_of_check 25 10 14 11 9 4 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 9 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 9. -/
theorem distance_attained : logical.1 < 2 ^ 25 ∧ logical.2 < 2 ^ 25 ∧ weight 25 logical = 9 ∧
    (∀ i, i < 28 → anti 35 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 14 → t < 2 ^ 14 → prod gen 14 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C25_7_9_10
