import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[14,3,6;3]]. Qubits 0 to 13 go through the channel;
qubits 14 to 16 are the receiver's halves of 3 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  10000003020213
  01000002312203
  00100003203323
  00010003011001
  00001002320313
  00000103111230
  00000010211113
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C14_3_6_3

def gens : List Pauli :=
  [(12417, 10880), (10880, 6657), (25346, 11648), (11648, 20098),
   (44164, 15744), (15744, 37124), (108168, 16512), (16512, 124424),
   (96528, 109440), (109440, 53904), (55200, 88192), (88192, 102176),
   (65088, 123136), (123136, 73536)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(18, 63), (100, 86), (123, 17), (106, 6),
   (99, 55), (85, 36), (8, 87)]
def czs : List Pauli :=
  [(63, 45), (86, 50), (17, 106), (6, 108),
   (55, 84), (36, 113), (87, 95)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 7 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(20, 115), (115, 103), (92, 74), (74, 22),
   (99, 121), (121, 26), (74, 114), (114, 56),
   (19, 47), (47, 60), (105, 116), (116, 29),
   (70, 31), (31, 89)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(97, 85), (7, 91), (51, 112), (124, 86),
   (126, 109), (25, 61), (65, 47)]
def czs' : List Pauli :=
  [(85, 52), (91, 92), (112, 67), (86, 42),
   (109, 19), (61, 36), (47, 110)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(2, 0), (4, 0), (12, 2)]
def vs : List (Nat × Nat) :=
  [(0, 2), (0, 4), (2, 14)]
/-- Products of generators whose channel parts form 3 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 7 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 7 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (4181, 36)

theorem size : gens.length = 14 ∧ 14 + 3 - 14 = 3 := by decide +kernel
theorem small : allBelow 14 (fun i => decide ((gen i).1 < 2 ^ 17) &&
    decide ((gen i).2 < 2 ^ 17)) = true := by decide +kernel
theorem systematic : systematicB 7 gen = true := by decide +kernel
theorem columns : colsB 7 7 (fun i => tail 7 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 7
    (fun i => tail 7 (prod gen 7 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 7 7 (fun i => prod gen 7 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 17 14 gen = true := by decide +kernel
theorem ebits_check : pairsB 14 3 U V = true := by decide +kernel
theorem search : go 7 6 3 CX CZ 7 0 0 0 0 = true := by decide +kernel
theorem search' : go 7 6 3 CX' CZ' 7 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 17 14 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 7 (logical.1 % 2 ^ 7) (logical.2 % 2 ^ 7) ≠ logical) = true := by
  decide +kernel

/-- The 14 generators commute pairwise on the 17 qubits. -/
theorem commute (i : Nat) (hi : i < 14) (j : Nat) (hj : j < 14) :
    anti 17 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 7) (ht : t < 2 ^ 7)
    (h : prod gen 7 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 3 anticommuting pairs, so it needs 3 ebits. -/
theorem ebits (k : Nat) (hk : k < 3) (l : Nat) (hl : l < 3) :
    anti 14 (U k) (V l) = decide (k = l) ∧ anti 14 (U k) (U l) = false ∧
    anti 14 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 6 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 14) (h2 : e.2 < 2 ^ 14) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 14 → anti 17 e (gen i) = false) : 6 ≤ weight 14 e :=
  distance_of_check 14 3 7 7 6 3 3 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 6 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 6. -/
theorem distance_attained : logical.1 < 2 ^ 14 ∧ logical.2 < 2 ^ 14 ∧ weight 14 logical = 6 ∧
    (∀ i, i < 14 → anti 17 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 7 → t < 2 ^ 7 → prod gen 7 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C14_3_6_3
