import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[25,8,9;11]]. Qubits 0 to 24 go through the channel;
qubits 25 to 35 are the receiver's halves of 11 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000000000021133322310
  0100000000000023012233232
  0010000000000033202232110
  0001000000000032233110213
  0000100000000020332312013
  0000010000000011201101033
  0000001000000010330033322
  0000000100000021002121212
  0000000010000010030123030
  0000000001000011320323103
  0000000000100020122112200
  0000000000010020103132113
  0000000000001022322030331
  0000000000000110233002013
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C25_8_9_11

def gens : List Pauli :=
  [(47153153, 8273920), (8273920, 45203457), (78807042, 33341440), (33341440, 89014274),
   (181452804, 37601280), (37601280, 149749764), (463355912, 21479424), (21479424, 450461704),
   (698023952, 187645952), (1261387776, 45367312), (162316320, 562102272), (25231360, 1747828768),
   (3362996288, 334692352), (6240272384, 461389888), (10245144704, 1297367040), (17940365312, 805093504),
   (1219117312, 2830237696), (1756495872, 8054653184), (2305409536, 23072538624), (4818927616, 11648811520),
   (36072653824, 711344128), (711344128, 36180018176), (36370712576, 8375255040), (859062272, 39810844672),
   (7546671104, 36387143680), (38534627328, 35853357056), (23077478400, 10890969088), (33976418304, 32591929344)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(16371, 7327), (4777, 4110), (11309, 12924), (5634, 14169),
   (5302, 15519), (3502, 535), (1945, 7111), (11445, 12119),
   (3726, 5323), (10461, 4450), (4290, 11002)]
def czs : List Pauli :=
  [(7327, 9068), (4110, 679), (12924, 7761), (14169, 8539),
   (15519, 10281), (535, 4025), (7111, 7262), (12119, 994),
   (5323, 6725), (4450, 14783), (11002, 14904)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 14 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(2105, 1658), (1658, 3651), (4447, 276), (276, 4171),
   (8465, 1849), (1849, 9768), (1877, 341), (341, 1536),
   (1189, 1845), (1845, 912), (1600, 191), (191, 1791),
   (1477, 1394), (1394, 183), (1471, 286), (286, 1185),
   (1197, 684), (684, 1537), (767, 1376), (1376, 1951),
   (1564, 1259), (1259, 759), (594, 1472), (1472, 1938),
   (1983, 615), (615, 1496), (121, 448), (448, 441)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(10211, 5180), (3683, 5345), (1632, 4538), (12838, 1445),
   (15984, 255), (9444, 6005), (5155, 15945), (16112, 11552),
   (14864, 10974), (3901, 4373), (7085, 3669)]
def czs' : List Pauli :=
  [(5180, 13279), (5345, 6786), (4538, 6106), (1445, 14211),
   (255, 16015), (6005, 13201), (15945, 10858), (11552, 5072),
   (10974, 4302), (4373, 7720), (3669, 5624)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (5, 1), (12, 1),
   (20, 4), (4, 16), (64, 29), (29, 93),
   (180, 55), (55, 131), (1079, 16)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 4), (1, 13),
   (37, 1), (36, 37), (293, 20), (305, 293),
   (278, 582), (848, 278), (16, 1063)]
/-- Products of generators whose channel parts form 11 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 14 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 14 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (10491146, 8390538)

theorem size : gens.length = 28 ∧ 25 + 11 - 28 = 8 := by decide +kernel
theorem small : allBelow 28 (fun i => decide ((gen i).1 < 2 ^ 36) &&
    decide ((gen i).2 < 2 ^ 36)) = true := by decide +kernel
theorem systematic : systematicB 14 gen = true := by decide +kernel
theorem columns : colsB 14 11 (fun i => tail 14 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 14
    (fun i => tail 11 (prod gen 14 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 14 11 (fun i => prod gen 14 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 36 28 gen = true := by decide +kernel
theorem ebits_check : pairsB 25 11 U V = true := by decide +kernel
theorem search : go 14 9 4 CX CZ 11 0 0 0 0 = true := by decide +kernel
theorem search' : go 14 9 5 CX' CZ' 11 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 36 28 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 14 (logical.1 % 2 ^ 14) (logical.2 % 2 ^ 14) ≠ logical) = true := by
  decide +kernel

/-- The 28 generators commute pairwise on the 36 qubits. -/
theorem commute (i : Nat) (hi : i < 28) (j : Nat) (hj : j < 28) :
    anti 36 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 14) (ht : t < 2 ^ 14)
    (h : prod gen 14 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 11 anticommuting pairs, so it needs 11 ebits. -/
theorem ebits (k : Nat) (hk : k < 11) (l : Nat) (hl : l < 11) :
    anti 25 (U k) (V l) = decide (k = l) ∧ anti 25 (U k) (U l) = false ∧
    anti 25 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 9 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 25) (h2 : e.2 < 2 ^ 25) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 28 → anti 36 e (gen i) = false) : 9 ≤ weight 25 e :=
  distance_of_check 25 11 14 11 9 4 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 9 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 9. -/
theorem distance_attained : logical.1 < 2 ^ 25 ∧ logical.2 < 2 ^ 25 ∧ weight 25 logical = 9 ∧
    (∀ i, i < 28 → anti 36 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 14 → t < 2 ^ 14 → prod gen 14 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C25_8_9_11
