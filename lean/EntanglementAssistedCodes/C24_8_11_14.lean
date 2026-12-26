import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[24,8,11;14]]. Qubits 0 to 23 go through the channel;
qubits 24 to 37 are the receiver's halves of 14 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000000000023130121
  010000000000000110012031
  001000000000000233312122
  000100000000000103202131
  000010000000000030021102
  000001000000000131013332
  000000100000000102210102
  000000010000000303211021
  000000001000000113323002
  000000000100000322111131
  000000000010000300303132
  000000000001000220113202
  000000000000100112100301
  000000000000010012031321
  000000000000001130330212
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C24_8_11_14

def gens : List Pauli :=
  [(28180481, 4915200), (38469632, 15007745), (13205506, 22020096), (22020096, 60391426),
   (70189060, 14123008), (215449600, 16285700), (350388232, 39190528), (240517120, 297041928),
   (774963216, 294191104), (2055798784, 330825744), (58425376, 116457472), (133234688, 160071712),
   (522747968, 746979328), (92667904, 1420722240), (2308604032, 306610176), (4635131904, 299630720),
   (1528267008, 2157838336), (2778595328, 6719897856), (9663447552, 6698532864), (8158150656, 13266518528),
   (21432140800, 366247936), (40262467584, 195036160), (137172355072, 10497392640), (29287874560, 69318051840),
   (5580886016, 26090799104), (33204338688, 60440416256), (167029317632, 126456823808), (87248470016, 252125061120),
   (268105007104, 103677755392), (121528713216, 164330782720)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(22894, 3716), (15107, 18997), (12896, 13261), (6857, 17868),
   (3062, 24849), (8862, 3374), (20061, 30752), (24709, 9903),
   (32767, 19828)]
def czs : List Pauli :=
  [(3716, 22506), (18997, 28982), (13261, 429), (17868, 24325),
   (24849, 27367), (3374, 12208), (30752, 13949), (9903, 17962),
   (19828, 12939)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 15 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(562, 424), (424, 922), (1266, 23), (23, 1253),
   (2454, 340), (340, 2242), (4302, 459), (459, 4357),
   (8602, 492), (492, 8310), (16505, 51), (51, 16458),
   (361, 28), (28, 373), (35, 477), (477, 510),
   (406, 458), (458, 92), (191, 494), (494, 337),
   (181, 88), (88, 237), (14, 391), (391, 393),
   (302, 322), (322, 108), (134, 97), (97, 231),
   (157, 150), (150, 11)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(28234, 10410), (24757, 23338), (13786, 19158), (23969, 2009),
   (977, 17638), (13522, 8753), (14326, 14236), (11399, 19353),
   (2761, 7069)]
def czs' : List Pauli :=
  [(10410, 18144), (23338, 15263), (19158, 32524), (2009, 23160),
   (17638, 18231), (8753, 5859), (14236, 106), (19353, 26398),
   (7069, 4436)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (4, 0), (4, 4),
   (15, 2), (16, 8), (24, 16), (132, 11),
   (11, 143), (681, 289), (1184, 27), (27, 1211),
   (4085, 1777), (9734, 7013)]
def vs : List (Nat × Nat) :=
  [(2, 0), (3, 2), (34, 3), (7, 33),
   (2, 13), (107, 37), (37, 78), (274, 23),
   (385, 281), (289, 904), (4401, 796), (5773, 4394),
   (1777, 2308), (7013, 15715)]
/-- Products of generators whose channel parts form 14 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 15 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 15 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (4219013, 9903)

theorem size : gens.length = 30 ∧ 24 + 14 - 30 = 8 := by decide +kernel
theorem small : allBelow 30 (fun i => decide ((gen i).1 < 2 ^ 38) &&
    decide ((gen i).2 < 2 ^ 38)) = true := by decide +kernel
theorem systematic : systematicB 15 gen = true := by decide +kernel
theorem columns : colsB 15 9 (fun i => tail 15 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 15
    (fun i => tail 9 (prod gen 15 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 15 9 (fun i => prod gen 15 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 38 30 gen = true := by decide +kernel
theorem ebits_check : pairsB 24 14 U V = true := by decide +kernel
theorem search : go 15 11 5 CX CZ 9 0 0 0 0 = true := by decide +kernel
theorem search' : go 15 11 6 CX' CZ' 9 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 38 30 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 15 (logical.1 % 2 ^ 15) (logical.2 % 2 ^ 15) ≠ logical) = true := by
  decide +kernel

/-- The 30 generators commute pairwise on the 38 qubits. -/
theorem commute (i : Nat) (hi : i < 30) (j : Nat) (hj : j < 30) :
    anti 38 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 15) (ht : t < 2 ^ 15)
    (h : prod gen 15 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 14 anticommuting pairs, so it needs 14 ebits. -/
theorem ebits (k : Nat) (hk : k < 14) (l : Nat) (hl : l < 14) :
    anti 24 (U k) (V l) = decide (k = l) ∧ anti 24 (U k) (U l) = false ∧
    anti 24 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 11 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 24) (h2 : e.2 < 2 ^ 24) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 30 → anti 38 e (gen i) = false) : 11 ≤ weight 24 e :=
  distance_of_check 24 14 15 9 11 5 6 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 11 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 11. -/
theorem distance_attained : logical.1 < 2 ^ 24 ∧ logical.2 < 2 ^ 24 ∧ weight 24 logical = 11 ∧
    (∀ i, i < 30 → anti 38 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 15 → t < 2 ^ 15 → prod gen 15 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C24_8_11_14
