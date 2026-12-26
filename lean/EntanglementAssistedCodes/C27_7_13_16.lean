import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[27,7,13;16]]. Qubits 0 to 26 go through the channel;
qubits 27 to 42 are the receiver's halves of 16 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000000000000313200110
  010000000000000000301133200
  001000000000000000132131000
  000100000000000000110301032
  000010000000000000110023310
  000001000000000000033201310
  000000100000000000300111203
  000000010000000000003113021
  000000001000000000023330011
  000000000100000000332301001
  000000000010000000031002113
  000000000001000000021310301
  000000000000100000201030131
  000000000000010000130013032
  000000000000001000103002133
  000000000000000100310120330
  000000000000000010211030303
  000000000000000001000313123
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C27_7_13_16

def gens : List Pauli :=
  [(186384385, 3407872), (3407872, 187170817), (284426242, 163840000), (700710912, 154140674),
   (149684228, 542638080), (5767168, 414449668), (1923874824, 505413632), (505413632, 2089549832),
   (3951820816, 566231040), (7277117440, 1514930192), (11200364576, 288882688), (6999769088, 9573498912),
   (31488999488, 10284695552), (12432179200, 17479761984), (619708544, 3801088000), (4069523456, 5744099456),
   (50305433856, 3765960704), (110871707648, 14328267008), (241267638784, 19465502720), (363868192768, 21551383040),
   (17701536768, 61547741184), (27456438272, 79382447104), (971961796608, 122962837504), (1806053146624, 65973782528),
   (1408737742848, 12251824128), (978619465728, 22365343744), (544165601280, 551073349632), (763942666240, 1126560964608),
   (6695436288, 303173730304), (32322355200, 168468692992), (4052489109504, 1967015591936), (5329169678336, 785448992768),
   (3551356583936, 6439183843328), (1454605860864, 2928632725504), (6084859396096, 3134363533312), (6151846494208, 7871790186496)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(94236, 102979), (100633, 12068), (73222, 17317), (32999, 133929),
   (174288, 102678), (18028, 156818), (152643, 100466), (132529, 192648),
   (15240, 222280)]
def czs : List Pauli :=
  [(102979, 57951), (12068, 108093), (17317, 89507), (133929, 166862),
   (102678, 211398), (156818, 140030), (100466, 252977), (192648, 62777),
   (222280, 221120)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 18 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(766, 465), (465, 815), (1435, 315), (315, 1184),
   (2330, 75), (75, 2385), (4147, 71), (71, 4212),
   (8518, 217), (217, 8607), (16532, 290), (290, 16822),
   (33100, 366), (366, 32802), (65776, 86), (86, 65702),
   (131205, 74), (74, 131279), (313, 11), (11, 306),
   (369, 460), (460, 189), (45, 75), (75, 102),
   (414, 179), (179, 301), (76, 499), (499, 447),
   (490, 483), (483, 9), (338, 309), (309, 103),
   (453, 192), (192, 261), (509, 386), (386, 127)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(259349, 64031), (175089, 162798), (245177, 33992), (161041, 3926),
   (140860, 45203), (179947, 61538), (166156, 93661), (9650, 226321),
   (78389, 189539)]
def czs' : List Pauli :=
  [(64031, 200458), (162798, 53279), (33992, 211313), (3926, 162375),
   (45203, 169647), (61538, 151177), (93661, 255185), (226321, 217507),
   (189539, 251478)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 1), (1, 3), (11, 6),
   (30, 5), (27, 30), (61, 1), (109, 41),
   (442, 27), (417, 442), (688, 489), (489, 857),
   (4056, 1725), (2405, 4056), (61055, 11694), (11694, 50129)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 5), (5, 0), (6, 13),
   (130, 14), (16, 137), (1, 60), (41, 68),
   (1088, 88), (88, 1048), (104, 16582), (16558, 104),
   (8969, 818), (3306, 9862), (11966, 85530), (102107, 784)]
/-- Products of generators whose channel parts form 16 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 18 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 18 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (67124104, 222280)

theorem size : gens.length = 36 ∧ 27 + 16 - 36 = 7 := by decide +kernel
theorem small : allBelow 36 (fun i => decide ((gen i).1 < 2 ^ 43) &&
    decide ((gen i).2 < 2 ^ 43)) = true := by decide +kernel
theorem systematic : systematicB 18 gen = true := by decide +kernel
theorem columns : colsB 18 9 (fun i => tail 18 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 18
    (fun i => tail 9 (prod gen 18 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 18 9 (fun i => prod gen 18 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 43 36 gen = true := by decide +kernel
theorem ebits_check : pairsB 27 16 U V = true := by decide +kernel
theorem search : go 18 13 6 CX CZ 9 0 0 0 0 = true := by decide +kernel
theorem search' : go 18 13 7 CX' CZ' 9 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 43 36 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 18 (logical.1 % 2 ^ 18) (logical.2 % 2 ^ 18) ≠ logical) = true := by
  decide +kernel

/-- The 36 generators commute pairwise on the 43 qubits. -/
theorem commute (i : Nat) (hi : i < 36) (j : Nat) (hj : j < 36) :
    anti 43 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 18) (ht : t < 2 ^ 18)
    (h : prod gen 18 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 16 anticommuting pairs, so it needs 16 ebits. -/
theorem ebits (k : Nat) (hk : k < 16) (l : Nat) (hl : l < 16) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 13 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 36 → anti 43 e (gen i) = false) : 13 ≤ weight 27 e :=
  distance_of_check 27 16 18 9 13 6 7 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 13 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 13. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 13 ∧
    (∀ i, i < 36 → anti 43 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 18 → t < 2 ^ 18 → prod gen 18 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C27_7_13_16
