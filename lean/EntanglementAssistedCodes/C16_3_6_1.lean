import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[16,3,6;1]]. Qubits 0 to 15 go through the channel;
qubits 16 to 16 are the receiver's halves of 1 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000332102002
  0100000323111233
  0010000212122010
  0001000103123133
  0000100123110311
  0000010121133332
  0000001011102220
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C16_3_6_1

def gens : List Pauli :=
  [(66945, 37760), (37760, 103937), (56962, 58240), (58240, 15618),
   (17668, 6784), (6784, 24452), (128648, 55808), (55808, 76936),
   (126608, 8960), (8960, 118160), (32416, 63744), (63744, 34720),
   (67392, 28672), (28672, 96064)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(60, 7), (118, 51), (101, 31), (127, 0),
   (30, 44), (71, 109), (74, 114), (84, 106),
   (49, 43)]
def czs : List Pauli :=
  [(7, 59), (51, 69), (31, 122), (0, 127),
   (44, 50), (109, 42), (114, 56), (106, 62),
   (43, 26)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 7 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(86, 3), (3, 85), (100, 20), (20, 112),
   (57, 63), (63, 6), (111, 101), (101, 10),
   (51, 90), (90, 105), (57, 77), (77, 116),
   (72, 3), (3, 75)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(81, 109), (76, 85), (37, 46), (88, 52),
   (35, 22), (50, 12), (115, 56), (122, 46),
   (41, 119)]
def czs' : List Pauli :=
  [(109, 60), (85, 25), (46, 11), (52, 108),
   (22, 53), (12, 62), (56, 75), (46, 84),
   (119, 94)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0)]
def vs : List (Nat × Nat) :=
  [(0, 1)]
/-- Products of generators whose channel parts form 1 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 7 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 7 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (32817, 43)

theorem size : gens.length = 14 ∧ 16 + 1 - 14 = 3 := by decide +kernel
theorem small : allBelow 14 (fun i => decide ((gen i).1 < 2 ^ 17) &&
    decide ((gen i).2 < 2 ^ 17)) = true := by decide +kernel
theorem systematic : systematicB 7 gen = true := by decide +kernel
theorem columns : colsB 7 9 (fun i => tail 7 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 7
    (fun i => tail 9 (prod gen 7 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 7 9 (fun i => prod gen 7 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 17 14 gen = true := by decide +kernel
theorem ebits_check : pairsB 16 1 U V = true := by decide +kernel
theorem search : go 7 6 4 CX CZ 9 0 0 0 0 = true := by decide +kernel
theorem search' : go 7 6 4 CX' CZ' 9 0 0 0 0 = true := by decide +kernel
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

/-- On the channel qubits the group contains 1 anticommuting pairs, so it needs 1 ebits. -/
theorem ebits (k : Nat) (hk : k < 1) (l : Nat) (hl : l < 1) :
    anti 16 (U k) (V l) = decide (k = l) ∧ anti 16 (U k) (U l) = false ∧
    anti 16 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 6 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 16) (h2 : e.2 < 2 ^ 16) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 14 → anti 17 e (gen i) = false) : 6 ≤ weight 16 e :=
  distance_of_check 16 1 7 9 6 4 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 6 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 6. -/
theorem distance_attained : logical.1 < 2 ^ 16 ∧ logical.2 < 2 ^ 16 ∧ weight 16 logical = 6 ∧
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

end EaCodes.C16_3_6_1
