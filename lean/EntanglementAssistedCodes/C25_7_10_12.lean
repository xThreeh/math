import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[25,7,10;12]]. Qubits 0 to 24 go through the channel;
qubits 25 to 36 are the receiver's halves of 12 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000000000000222110030
  0100000000000003022012031
  0010000000000000312012111
  0001000000000002110213110
  0000100000000001133132010
  0000010000000001022313221
  0000001000000001212010103
  0000000100000000300302113
  0000000010000000020330023
  0000000001000002230023233
  0000000000100003013000232
  0000000000010001002101320
  0000000000001001022120213
  0000000000000100301323010
  0000000000000011203022331
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C25_7_10_12

def gens : List Pauli :=
  [(43515905, 8847360), (8847360, 35586049), (93356034, 10911744), (145129472, 20316162),
   (64159748, 170196992), (35979264, 100007940), (452132872, 136871936), (203980800, 383483912),
   (647987216, 104202240), (171311104, 749305872), (2134409248, 1022230528), (888012800, 1272348704),
   (3981606976, 1728380928), (6023348224, 240615488), (2613641344, 4616421376), (522780672, 2162163840),
   (14446756096, 5496242176), (20528627712, 2659320064), (13583385088, 24124817408), (502497280, 13829767680),
   (38663521280, 24927043584), (121362481152, 14113965056), (54398584832, 32459980800), (105474424832, 22157232128),
   (5092446208, 65386446848), (63171854336, 88430514176), (82689466368, 19767296000), (38960431104, 16484933632),
   (73513877504, 89874825216), (126247829504, 120144904192)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(23160, 1546), (16985, 25285), (5487, 4915), (14439, 23671),
   (6169, 8616), (29295, 29456), (18582, 25278), (5868, 24096),
   (14780, 20259), (17446, 6080)]
def czs : List Pauli :=
  [(1546, 23666), (25285, 8348), (4915, 1628), (23671, 25616),
   (8616, 14769), (29456, 383), (25278, 10792), (24096, 18636),
   (20259, 30367), (6080, 21478)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 15 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(1203, 309), (309, 1414), (2820, 71), (71, 2883),
   (4477, 191), (191, 4546), (8236, 217), (217, 8437),
   (17114, 870), (870, 16828), (250, 784), (784, 1002),
   (594, 301), (301, 895), (809, 910), (910, 167),
   (542, 475), (475, 965), (159, 126), (126, 225),
   (163, 318), (318, 413), (74, 389), (389, 463),
   (556, 708), (708, 232), (349, 536), (536, 837),
   (990, 564), (564, 490)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(12234, 2383), (18663, 1942), (11737, 24279), (23664, 10188),
   (1112, 26413), (21240, 18005), (31598, 4890), (24509, 6540),
   (28023, 3569), (8546, 28848)]
def czs' : List Pauli :=
  [(2383, 9861), (1942, 20337), (24279, 29454), (10188, 31676),
   (26413, 25461), (18005, 5293), (4890, 26740), (6540, 17969),
   (3569, 24710), (28848, 20946)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (0, 2), (12, 3),
   (18, 5), (63, 25), (114, 42), (42, 88),
   (511, 70), (70, 441), (2039, 104), (1951, 2039)]
def vs : List (Nat × Nat) :=
  [(0, 1), (1, 4), (5, 1), (3, 15),
   (5, 23), (25, 38), (15, 129), (252, 37),
   (241, 573), (819, 183), (4870, 745), (1310, 4487)]
/-- Products of generators whose channel parts form 12 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 15 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 15 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (27272207, 12583950)

theorem size : gens.length = 30 ∧ 25 + 12 - 30 = 7 := by decide +kernel
theorem small : allBelow 30 (fun i => decide ((gen i).1 < 2 ^ 37) &&
    decide ((gen i).2 < 2 ^ 37)) = true := by decide +kernel
theorem systematic : systematicB 15 gen = true := by decide +kernel
theorem columns : colsB 15 10 (fun i => tail 15 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 15
    (fun i => tail 10 (prod gen 15 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 15 10 (fun i => prod gen 15 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 37 30 gen = true := by decide +kernel
theorem ebits_check : pairsB 25 12 U V = true := by decide +kernel
theorem search : go 15 10 5 CX CZ 10 0 0 0 0 = true := by decide +kernel
theorem search' : go 15 10 5 CX' CZ' 10 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 37 30 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 15 (logical.1 % 2 ^ 15) (logical.2 % 2 ^ 15) ≠ logical) = true := by
  decide +kernel

/-- The 30 generators commute pairwise on the 37 qubits. -/
theorem commute (i : Nat) (hi : i < 30) (j : Nat) (hj : j < 30) :
    anti 37 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 15) (ht : t < 2 ^ 15)
    (h : prod gen 15 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 12 anticommuting pairs, so it needs 12 ebits. -/
theorem ebits (k : Nat) (hk : k < 12) (l : Nat) (hl : l < 12) :
    anti 25 (U k) (V l) = decide (k = l) ∧ anti 25 (U k) (U l) = false ∧
    anti 25 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 10 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 25) (h2 : e.2 < 2 ^ 25) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 30 → anti 37 e (gen i) = false) : 10 ≤ weight 25 e :=
  distance_of_check 25 12 15 10 10 5 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 10 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 10. -/
theorem distance_attained : logical.1 < 2 ^ 25 ∧ logical.2 < 2 ^ 25 ∧ weight 25 logical = 10 ∧
    (∀ i, i < 30 → anti 37 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 15 → t < 2 ^ 15 → prod gen 15 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C25_7_10_12
