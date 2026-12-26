import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[27,8,11;13]]. Qubits 0 to 26 go through the channel;
qubits 27 to 39 are the receiver's halves of 13 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000000000031022230000
  010000000000000030202112321
  001000000000000001322212132
  000100000000000023212101230
  000010000000000020220212312
  000001000000000033220310100
  000000100000000000320033332
  000000010000000011220232110
  000000001000000011302210212
  000000000100000002112223310
  000000000010000003211300201
  000000000001000003302002012
  000000000000100011113331021
  000000000000010022001232131
  000000000000001030310122001
  000000000000000113103200032
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C27_8_11_13

def gens : List Pauli :=
  [(138608641, 7929856), (7929856, 138018817), (492896258, 60096512), (60096512, 519307266),
   (860225540, 247201792), (247201792, 1039794180), (2057961480, 588709888), (588709888, 1505558536),
   (3141533712, 95223808), (95223808, 3203203088), (7942111264, 2016346112), (2016346112, 7001079840),
   (10800595008, 3620470784), (3620470784, 9999745088), (23677042816, 8202747904), (8202747904, 18986500224),
   (56275435776, 4919132160), (4919132160, 52604109056), (133740364288, 57612042240), (57612042240, 78559183360),
   (238575813632, 95313854464), (370191761408, 7467697152), (94254794752, 147313786880), (9874833408, 514298218496),
   (774654332928, 141237944320), (278676897792, 1051169067008), (10591674368, 25684017152), (25684017152, 32442097664),
   (778532896768, 862093377536), (862093377536, 266236084224), (5672239104, 449330675712), (37013815296, 316957622272)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(45464, 24635), (13189, 44584), (38586, 19966), (22269, 245),
   (12047, 39695), (58271, 47029), (17206, 29377), (30878, 27350),
   (9644, 1882), (7058, 45134), (64854, 35156)]
def czs : List Pauli :=
  [(24635, 53667), (44584, 40365), (19966, 56132), (245, 22024),
   (39695, 46080), (47029, 21546), (29377, 12791), (27350, 4680),
   (1882, 8950), (45134, 43996), (35156, 29698)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 16 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(3862, 920), (920, 3214), (5601, 1355), (1355, 4266),
   (9066, 1842), (1842, 9304), (18316, 1386), (1386, 17126),
   (34255, 433), (433, 33918), (615, 74), (74, 557),
   (1934, 508), (508, 1650), (1675, 1255), (1255, 620),
   (281, 1515), (1515, 1266), (331, 1928), (1928, 1731),
   (1465, 607), (607, 2022), (1612, 978), (978, 1438),
   (1235, 1154), (1154, 81), (1241, 1308), (1308, 453),
   (1023, 975), (975, 48), (1085, 1021), (1021, 1984)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(12832, 50578), (3931, 23982), (11449, 58560), (2231, 59243),
   (22868, 44117), (17914, 33244), (47068, 52714), (44811, 56273),
   (44032, 60255), (34536, 52741), (36693, 13198)]
def czs' : List Pauli :=
  [(50578, 63410), (23982, 21237), (58560, 51321), (59243, 61404),
   (44117, 62721), (33244, 50214), (52714, 31286), (56273, 29914),
   (60255, 18271), (52741, 18669), (13198, 48347)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0), (7, 1), (12, 7),
   (21, 1), (61, 9), (83, 29), (166, 36),
   (401, 31), (874, 282), (1684, 914), (914, 1286),
   (7847, 966)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 3), (1, 6), (7, 11),
   (1, 20), (9, 52), (29, 78), (36, 130),
   (31, 398), (282, 624), (3062, 372), (2690, 3062),
   (966, 7521)]
/-- Products of generators whose channel parts form 13 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 16 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 16 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (100691856, 67128600)

theorem size : gens.length = 32 ∧ 27 + 13 - 32 = 8 := by decide +kernel
theorem small : allBelow 32 (fun i => decide ((gen i).1 < 2 ^ 40) &&
    decide ((gen i).2 < 2 ^ 40)) = true := by decide +kernel
theorem systematic : systematicB 16 gen = true := by decide +kernel
theorem columns : colsB 16 11 (fun i => tail 16 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 16
    (fun i => tail 11 (prod gen 16 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 16 11 (fun i => prod gen 16 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 40 32 gen = true := by decide +kernel
theorem ebits_check : pairsB 27 13 U V = true := by decide +kernel
theorem search : go 16 11 5 CX CZ 11 0 0 0 0 = true := by decide +kernel
theorem search' : go 16 11 6 CX' CZ' 11 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 40 32 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 16 (logical.1 % 2 ^ 16) (logical.2 % 2 ^ 16) ≠ logical) = true := by
  decide +kernel

/-- The 32 generators commute pairwise on the 40 qubits. -/
theorem commute (i : Nat) (hi : i < 32) (j : Nat) (hj : j < 32) :
    anti 40 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 16) (ht : t < 2 ^ 16)
    (h : prod gen 16 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 13 anticommuting pairs, so it needs 13 ebits. -/
theorem ebits (k : Nat) (hk : k < 13) (l : Nat) (hl : l < 13) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 11 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 32 → anti 40 e (gen i) = false) : 11 ≤ weight 27 e :=
  distance_of_check 27 13 16 11 11 5 6 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 11 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 11. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 11 ∧
    (∀ i, i < 32 → anti 40 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 16 → t < 2 ^ 16 → prod gen 16 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C27_8_11_13
