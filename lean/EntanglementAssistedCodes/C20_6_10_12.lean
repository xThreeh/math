import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[20,6,10;12]]. Qubits 0 to 19 go through the channel;
qubits 20 to 31 are the receiver's halves of 12 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  10000000000002002212
  01000000000000202100
  00100000000000210032
  00010000000000201200
  00001000000002033311
  00000100000003010231
  00000010000003123211
  00000001000003332110
  00000000100003132301
  00000000010000023131
  00000000001003133033
  00000000000101333003
  00000000000012130332
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C20_6_10_12

def gens : List Pauli :=
  [(1310721, 729088), (2826240, 991233), (131074, 1130496), (81920, 3358722),
   (6586372, 1851392), (3948544, 7913476), (8454152, 1196032), (25313280, 3358728),
   (57638928, 3383296), (11771904, 40640528), (8167456, 16130048), (14032896, 19562528),
   (123560000, 28549120), (220438528, 49201216), (532078720, 23191552), (944889856, 64422016),
   (23781632, 131309568), (57909248, 179912960), (1277100544, 44400640), (3399843840, 52068864),
   (200139776, 355311616), (71147520, 735069184), (793372672, 1161412608), (1502199808, 2346723328),
   (482791424, 3614351360), (4207845376, 1805152256)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(6161, 5617), (5454, 2190), (612, 8144), (395, 4051),
   (747, 4473), (209, 5668), (4981, 7173)]
def czs : List Pauli :=
  [(5617, 3552), (2190, 7616), (8144, 7604), (4051, 3672),
   (4473, 5010), (5668, 5877), (7173, 3952)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 13 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(144, 46), (46, 190), (265, 51), (51, 314),
   (581, 53), (53, 624), (1108, 75), (75, 1055),
   (2066, 120), (120, 2154), (4193, 10), (10, 4203),
   (54, 23), (23, 33), (55, 111), (111, 88),
   (3, 77), (77, 78), (82, 63), (63, 109),
   (82, 53), (53, 103), (74, 116), (116, 62),
   (9, 86), (86, 95)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(5736, 1998), (7483, 4843), (7945, 8133), (7099, 953),
   (6287, 7766), (3703, 3735), (6068, 6552)]
def czs' : List Pauli :=
  [(1998, 4518), (4843, 4048), (8133, 204), (953, 6146),
   (7766, 1753), (3735, 224), (6552, 3628)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (6, 1), (10, 0),
   (10, 10), (28, 8), (120, 39), (95, 120),
   (182, 122), (204, 182), (522, 76), (582, 522)]
def vs : List (Nat × Nat) :=
  [(2, 0), (2, 2), (1, 7), (38, 5),
   (15, 35), (8, 20), (302, 63), (63, 273),
   (1382, 100), (100, 1282), (2522, 244), (766, 2402)]
/-- Products of generators whose channel parts form 12 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 13 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 13 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (262353, 5668)

theorem size : gens.length = 26 ∧ 20 + 12 - 26 = 6 := by decide +kernel
theorem small : allBelow 26 (fun i => decide ((gen i).1 < 2 ^ 32) &&
    decide ((gen i).2 < 2 ^ 32)) = true := by decide +kernel
theorem systematic : systematicB 13 gen = true := by decide +kernel
theorem columns : colsB 13 7 (fun i => tail 13 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 13
    (fun i => tail 7 (prod gen 13 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 13 7 (fun i => prod gen 13 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 32 26 gen = true := by decide +kernel
theorem ebits_check : pairsB 20 12 U V = true := by decide +kernel
theorem search : go 13 10 5 CX CZ 7 0 0 0 0 = true := by decide +kernel
theorem search' : go 13 10 5 CX' CZ' 7 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 32 26 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 13 (logical.1 % 2 ^ 13) (logical.2 % 2 ^ 13) ≠ logical) = true := by
  decide +kernel

/-- The 26 generators commute pairwise on the 32 qubits. -/
theorem commute (i : Nat) (hi : i < 26) (j : Nat) (hj : j < 26) :
    anti 32 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 13) (ht : t < 2 ^ 13)
    (h : prod gen 13 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 12 anticommuting pairs, so it needs 12 ebits. -/
theorem ebits (k : Nat) (hk : k < 12) (l : Nat) (hl : l < 12) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 10 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 26 → anti 32 e (gen i) = false) : 10 ≤ weight 20 e :=
  distance_of_check 20 12 13 7 10 5 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 10 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 10. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 10 ∧
    (∀ i, i < 26 → anti 32 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 13 → t < 2 ^ 13 → prod gen 13 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C20_6_10_12
