import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[24,7,12;15]]. Qubits 0 to 23 go through the channel;
qubits 24 to 38 are the receiver's halves of 15 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000000000020113023
  010000000000000011310300
  001000000000000010332220
  000100000000000022332332
  000010000000000023031102
  000001000000000011303003
  000000100000000021121121
  000000010000000001111111
  000000001000000022001230
  000000000100000022210101
  000000000010000021013211
  000000000001000010030113
  000000000000100021200222
  000000000000010010202121
  000000000000001013302211
  000000000000000113033320
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C24_7_12_15

def gens : List Pauli :=
  [(27000833, 13697024), (13697024, 21823489), (53411842, 2359296), (2359296, 51052546),
   (118292484, 8126464), (8126464, 124846084), (158072840, 33488896), (436142080, 9633800),
   (121241616, 260767744), (126550016, 280035344), (1050083360, 345243648), (345243648, 973275168),
   (1169555520, 256442368), (2269708288, 318701632), (1878917248, 2667577344), (520093696, 1761476736),
   (5055185152, 2321743872), (15475081216, 1999831296), (2292711936, 4295426048), (7919304704, 8601403904),
   (30045504512, 9666887680), (13156548608, 33938932736), (65245087744, 29721362432), (89850904576, 15357511680),
   (141885050880, 28972482560), (24677515264, 169381138432), (16502562816, 43223613440), (35573202944, 116500275200),
   (346361905152, 39849426944), (75282907136, 390371295232), (541505323008, 146573754368), (185362677760, 305550950400)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(65407, 5977), (6122, 49944), (12993, 29230), (1731, 34908),
   (25052, 58413), (32724, 54542), (64709, 45389), (30424, 6201)]
def czs : List Pauli :=
  [(5977, 59430), (49944, 54514), (29230, 16623), (34908, 36511),
   (58413, 34289), (54542, 43738), (45389, 19848), (6201, 28385)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 16 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(434, 30), (30, 428), (562, 116), (116, 582),
   (1081, 113), (113, 1096), (2050, 45), (45, 2095),
   (4185, 147), (147, 4298), (8437, 124), (124, 8329),
   (16634, 163), (163, 16473), (32989, 95), (95, 32898),
   (199, 20), (20, 211), (101, 181), (181, 208),
   (88, 197), (197, 157), (59, 110), (110, 85),
   (3, 243), (243, 240), (151, 145), (145, 6),
   (232, 105), (105, 129), (250, 21), (21, 239)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(52584, 63196), (41370, 6353), (44043, 36779), (33917, 18601),
   (8000, 46007), (36873, 23150), (39766, 23718), (55217, 13904)]
def czs' : List Pauli :=
  [(63196, 15284), (6353, 47435), (36779, 9120), (18601, 52436),
   (46007, 44279), (23150, 51815), (23718, 51184), (13904, 57825)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0), (6, 0), (9, 1),
   (8, 9), (32, 30), (83, 0), (0, 83),
   (468, 23), (451, 468), (1085, 879), (3584, 1824),
   (1824, 2336), (5077, 1320), (25802, 2636)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 3), (0, 6), (20, 4),
   (4, 16), (30, 62), (15, 178), (238, 15),
   (521, 82), (390, 588), (879, 1874), (8650, 965),
   (11279, 9962), (1320, 5885), (2636, 28294)]
/-- Products of generators whose channel parts form 15 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 16 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 16 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (6325009, 25667)

theorem size : gens.length = 32 ∧ 24 + 15 - 32 = 7 := by decide +kernel
theorem small : allBelow 32 (fun i => decide ((gen i).1 < 2 ^ 39) &&
    decide ((gen i).2 < 2 ^ 39)) = true := by decide +kernel
theorem systematic : systematicB 16 gen = true := by decide +kernel
theorem columns : colsB 16 8 (fun i => tail 16 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 16
    (fun i => tail 8 (prod gen 16 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 16 8 (fun i => prod gen 16 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 39 32 gen = true := by decide +kernel
theorem ebits_check : pairsB 24 15 U V = true := by decide +kernel
theorem search : go 16 12 6 CX CZ 8 0 0 0 0 = true := by decide +kernel
theorem search' : go 16 12 6 CX' CZ' 8 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 39 32 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 16 (logical.1 % 2 ^ 16) (logical.2 % 2 ^ 16) ≠ logical) = true := by
  decide +kernel

/-- The 32 generators commute pairwise on the 39 qubits. -/
theorem commute (i : Nat) (hi : i < 32) (j : Nat) (hj : j < 32) :
    anti 39 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 16) (ht : t < 2 ^ 16)
    (h : prod gen 16 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 15 anticommuting pairs, so it needs 15 ebits. -/
theorem ebits (k : Nat) (hk : k < 15) (l : Nat) (hl : l < 15) :
    anti 24 (U k) (V l) = decide (k = l) ∧ anti 24 (U k) (U l) = false ∧
    anti 24 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 12 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 24) (h2 : e.2 < 2 ^ 24) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 32 → anti 39 e (gen i) = false) : 12 ≤ weight 24 e :=
  distance_of_check 24 15 16 8 12 6 6 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 12 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 12. -/
theorem distance_attained : logical.1 < 2 ^ 24 ∧ logical.2 < 2 ^ 24 ∧ weight 24 logical = 12 ∧
    (∀ i, i < 32 → anti 39 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 16 → t < 2 ^ 16 → prod gen 16 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C24_7_12_15
