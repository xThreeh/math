import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[20,10,7;8]]. Qubits 0 to 19 go through the channel;
qubits 20 to 27 are the receiver's halves of 8 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  10000000021333201332
  01000000002112011230
  00100000020100301312
  00010000033102211110
  00001000023323031231
  00000100021220121213
  00000010001312121222
  00000001013302021001
  00000000131221201010
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C20_10_7_8

def gens : List Pauli :=
  [(1522689, 948736), (948736, 1656321), (2463746, 1451008), (5645312, 1293314),
   (2574340, 5915136), (1720832, 4000260), (8883720, 6317568), (23094784, 4712456),
   (8236048, 17219072), (2539008, 10162704), (58541088, 17472000), (27957760, 43507232),
   (128015424, 10397696), (215918592, 60814400), (17370752, 115387392), (132164608, 197763712),
   (87369472, 105929216), (194009600, 170228992)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(181, 317), (355, 154), (302, 497), (370, 305),
   (458, 219), (361, 269), (234, 240), (511, 0),
   (122, 119), (364, 83), (213, 101)]
def czs : List Pauli :=
  [(317, 392), (154, 505), (497, 223), (305, 67),
   (219, 273), (269, 100), (240, 26), (0, 511),
   (119, 13), (83, 319), (101, 176)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 9 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(408, 60), (60, 420), (507, 486), (486, 29),
   (96, 249), (249, 153), (438, 90), (90, 492),
   (444, 298), (298, 150), (398, 423), (423, 41),
   (111, 207), (207, 160), (366, 267), (267, 101),
   (377, 48), (48, 329)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(422, 228), (16, 250), (155, 99), (302, 221),
   (22, 269), (233, 311), (392, 78), (93, 102),
   (265, 178), (333, 492), (146, 492)]
def czs' : List Pauli :=
  [(228, 322), (250, 234), (99, 248), (221, 499),
   (269, 283), (311, 478), (78, 454), (102, 59),
   (178, 443), (492, 161), (492, 382)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 1), (1, 3), (15, 5),
   (5, 10), (53, 10), (127, 21), (106, 127)]
def vs : List (Nat × Nat) :=
  [(0, 1), (1, 5), (6, 0), (2, 16),
   (18, 2), (10, 63), (138, 32), (95, 191)]
/-- Products of generators whose channel parts form 8 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 9 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 9 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (524501, 101)

theorem size : gens.length = 18 ∧ 20 + 8 - 18 = 10 := by decide +kernel
theorem small : allBelow 18 (fun i => decide ((gen i).1 < 2 ^ 28) &&
    decide ((gen i).2 < 2 ^ 28)) = true := by decide +kernel
theorem systematic : systematicB 9 gen = true := by decide +kernel
theorem columns : colsB 9 11 (fun i => tail 9 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 9
    (fun i => tail 11 (prod gen 9 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 9 11 (fun i => prod gen 9 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 28 18 gen = true := by decide +kernel
theorem ebits_check : pairsB 20 8 U V = true := by decide +kernel
theorem search : go 9 7 4 CX CZ 11 0 0 0 0 = true := by decide +kernel
theorem search' : go 9 7 5 CX' CZ' 11 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 28 18 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 9 (logical.1 % 2 ^ 9) (logical.2 % 2 ^ 9) ≠ logical) = true := by
  decide +kernel

/-- The 18 generators commute pairwise on the 28 qubits. -/
theorem commute (i : Nat) (hi : i < 18) (j : Nat) (hj : j < 18) :
    anti 28 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 9) (ht : t < 2 ^ 9)
    (h : prod gen 9 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 8 anticommuting pairs, so it needs 8 ebits. -/
theorem ebits (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 8) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 18 → anti 28 e (gen i) = false) : 7 ≤ weight 20 e :=
  distance_of_check 20 8 9 11 7 4 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 7 ∧
    (∀ i, i < 18 → anti 28 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 9 → t < 2 ^ 9 → prod gen 9 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C20_10_7_8
