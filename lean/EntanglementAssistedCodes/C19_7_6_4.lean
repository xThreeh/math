import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[19,7,6;4]]. Qubits 0 to 18 go through the channel;
qubits 19 to 22 are the receiver's halves of 4 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000002000121023
  0100000021131100211
  0010000032111110031
  0001000022112132133
  0000100023302123223
  0000010000322132332
  0000001020220102310
  0000000101323123211
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C19_7_6_4

def gens : List Pauli :=
  [(827393, 410112), (410112, 713217), (1981954, 592128), (592128, 1521410),
   (3046660, 656128), (656128, 2391556), (8350728, 971520), (971520, 7454472),
   (2926096, 4708096), (4708096, 7041296), (222240, 6806528), (6806528, 6600736),
   (204864, 5344512), (5344512, 5418304), (7255680, 6413312), (6413312, 1010304)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(90, 94), (143, 29), (78, 240), (236, 226),
   (62, 184), (255, 0), (149, 185), (105, 248),
   (154, 242), (211, 61), (166, 57)]
def czs : List Pauli :=
  [(94, 4), (29, 146), (240, 190), (226, 14),
   (184, 134), (0, 255), (185, 44), (248, 145),
   (242, 104), (61, 238), (57, 159)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 8 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(141, 6), (6, 139), (45, 105), (105, 68),
   (242, 53), (53, 199), (250, 189), (189, 71),
   (5, 222), (222, 219), (57, 166), (166, 159),
   (245, 92), (92, 169), (5, 18), (18, 23)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(253, 14), (189, 177), (174, 125), (113, 90),
   (176, 220), (64, 46), (30, 82), (117, 56),
   (122, 177), (31, 199), (228, 199)]
def czs' : List Pauli :=
  [(14, 243), (177, 12), (125, 211), (90, 43),
   (220, 108), (46, 110), (82, 76), (56, 77),
   (177, 203), (199, 216), (199, 35)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1), (5, 1), (15, 1)]
def vs : List (Nat × Nat) :=
  [(0, 1), (1, 2), (1, 4), (1, 14)]
/-- Products of generators whose channel parts form 4 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 8 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 8 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (327685, 262228)

theorem size : gens.length = 16 ∧ 19 + 4 - 16 = 7 := by decide +kernel
theorem small : allBelow 16 (fun i => decide ((gen i).1 < 2 ^ 23) &&
    decide ((gen i).2 < 2 ^ 23)) = true := by decide +kernel
theorem systematic : systematicB 8 gen = true := by decide +kernel
theorem columns : colsB 8 11 (fun i => tail 8 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 8
    (fun i => tail 11 (prod gen 8 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 8 11 (fun i => prod gen 8 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 23 16 gen = true := by decide +kernel
theorem ebits_check : pairsB 19 4 U V = true := by decide +kernel
theorem search : go 8 6 4 CX CZ 11 0 0 0 0 = true := by decide +kernel
theorem search' : go 8 6 5 CX' CZ' 11 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 23 16 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 8 (logical.1 % 2 ^ 8) (logical.2 % 2 ^ 8) ≠ logical) = true := by
  decide +kernel

/-- The 16 generators commute pairwise on the 23 qubits. -/
theorem commute (i : Nat) (hi : i < 16) (j : Nat) (hj : j < 16) :
    anti 23 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 8) (ht : t < 2 ^ 8)
    (h : prod gen 8 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 4 anticommuting pairs, so it needs 4 ebits. -/
theorem ebits (k : Nat) (hk : k < 4) (l : Nat) (hl : l < 4) :
    anti 19 (U k) (V l) = decide (k = l) ∧ anti 19 (U k) (U l) = false ∧
    anti 19 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 6 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 19) (h2 : e.2 < 2 ^ 19) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 16 → anti 23 e (gen i) = false) : 6 ≤ weight 19 e :=
  distance_of_check 19 4 8 11 6 4 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 6 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 6. -/
theorem distance_attained : logical.1 < 2 ^ 19 ∧ logical.2 < 2 ^ 19 ∧ weight 19 logical = 6 ∧
    (∀ i, i < 16 → anti 23 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 8 → t < 2 ^ 8 → prod gen 8 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C19_7_6_4
