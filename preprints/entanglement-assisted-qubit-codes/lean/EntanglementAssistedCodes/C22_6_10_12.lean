import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[22,6,10;12]]. Qubits 0 to 21 go through the channel;
qubits 22 to 33 are the receiver's halves of 12 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000000000003100323
  0100000000000030023213
  0010000000000032321320
  0001000000000001322033
  0000100000000013312302
  0000010000000023310123
  0000001000000021203033
  0000000100000012313300
  0000000010000033300102
  0000000001000023023031
  0000000000100003102233
  0000000000010030213312
  0000000000001030211330
  0000000000000132033231
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C22_6_10_12

def gens : List Pauli :=
  [(6914049, 3702784), (12091392, 1114113), (7618562, 11419648), (3031040, 5898242),
   (26034180, 1818624), (47955968, 1474564), (11632648, 24576000), (11993088, 63340552),
   (114016272, 36536320), (57507840, 86392848), (153845792, 70369280), (103923712, 203046944),
   (397705280, 16072704), (20267008, 344047680), (747585664, 76382208), (72187904, 675463296),
   (1086963968, 165789696), (144818176, 1269301504), (2662629888, 2039922688), (6364250112, 1734492672),
   (8928723968, 1530691584), (1480359936, 9899410432), (22956032, 4662837248), (376258560, 2545092608),
   (10793930752, 12693618688), (14849490944, 8393265152), (8803213312, 5504942080), (1222557696, 11880931328)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(752, 15206), (8396, 10165), (7233, 6652), (6846, 8718),
   (5148, 11994), (9506, 15511), (2087, 13933), (11024, 3451)]
def czs : List Pauli :=
  [(15206, 14742), (10165, 1913), (6652, 1469), (8718, 14512),
   (11994, 15046), (15511, 6581), (13933, 15946), (3451, 9835)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 14 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(405, 247), (247, 354), (663, 23), (23, 640),
   (1111, 185), (185, 1262), (2150, 71), (71, 2081),
   (4303, 96), (96, 4271), (8360, 196), (196, 8300),
   (121, 93), (93, 36), (248, 163), (163, 91),
   (203, 194), (194, 9), (198, 70), (70, 128),
   (152, 102), (102, 254), (19, 120), (120, 107),
   (35, 63), (63, 28), (53, 240), (240, 197)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(10648, 4303), (3221, 6027), (13428, 5739), (7604, 6212),
   (5248, 14407), (3197, 15509), (11429, 12153), (9750, 8613)]
def czs' : List Pauli :=
  [(4303, 14679), (6027, 6942), (5739, 8735), (6212, 1520),
   (14407, 11463), (15509, 12520), (12153, 988), (8613, 1971)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (4, 1), (1, 5),
   (27, 12), (40, 22), (93, 11), (188, 12),
   (284, 62), (587, 492), (492, 935), (1126, 326)]
def vs : List (Nat × Nat) :=
  [(0, 2), (3, 0), (8, 3), (11, 8),
   (12, 23), (22, 62), (11, 86), (12, 176),
   (62, 290), (65, 2120), (2057, 65), (326, 1312)]
/-- Products of generators whose channel parts form 12 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 14 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 14 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (1049948, 2101254)

theorem size : gens.length = 28 ∧ 22 + 12 - 28 = 6 := by decide +kernel
theorem small : allBelow 28 (fun i => decide ((gen i).1 < 2 ^ 34) &&
    decide ((gen i).2 < 2 ^ 34)) = true := by decide +kernel
theorem systematic : systematicB 14 gen = true := by decide +kernel
theorem columns : colsB 14 8 (fun i => tail 14 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 14
    (fun i => tail 8 (prod gen 14 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 14 8 (fun i => prod gen 14 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 34 28 gen = true := by decide +kernel
theorem ebits_check : pairsB 22 12 U V = true := by decide +kernel
theorem search : go 14 10 5 CX CZ 8 0 0 0 0 = true := by decide +kernel
theorem search' : go 14 10 5 CX' CZ' 8 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 34 28 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 14 (logical.1 % 2 ^ 14) (logical.2 % 2 ^ 14) ≠ logical) = true := by
  decide +kernel

/-- The 28 generators commute pairwise on the 34 qubits. -/
theorem commute (i : Nat) (hi : i < 28) (j : Nat) (hj : j < 28) :
    anti 34 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 14) (ht : t < 2 ^ 14)
    (h : prod gen 14 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 12 anticommuting pairs, so it needs 12 ebits. -/
theorem ebits (k : Nat) (hk : k < 12) (l : Nat) (hl : l < 12) :
    anti 22 (U k) (V l) = decide (k = l) ∧ anti 22 (U k) (U l) = false ∧
    anti 22 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 10 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 22) (h2 : e.2 < 2 ^ 22) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 28 → anti 34 e (gen i) = false) : 10 ≤ weight 22 e :=
  distance_of_check 22 12 14 8 10 5 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 10 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 10. -/
theorem distance_attained : logical.1 < 2 ^ 22 ∧ logical.2 < 2 ^ 22 ∧ weight 22 logical = 10 ∧
    (∀ i, i < 28 → anti 34 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 14 → t < 2 ^ 14 → prod gen 14 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C22_6_10_12
