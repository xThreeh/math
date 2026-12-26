import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[13,4,7;7]]. Qubits 0 to 12 go through the channel;
qubits 13 to 19 are the receiver's halves of 7 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000001232
  0100000022200
  0010000023110
  0001000013312
  0000100020222
  0000010010213
  0000001032103
  0000000122011
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C13_4_7_7

def gens : List Pauli :=
  [(10753, 7168), (7168, 13825), (24578, 9984), (9984, 18178),
   (52740, 25344), (25344, 44292), (102152, 13824), (144896, 47368),
   (57360, 146688), (15616, 122128), (178464, 168960), (234496, 77088),
   (488768, 78592), (602880, 214592), (194688, 369408), (238336, 1006464)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(190, 214), (195, 206), (119, 59), (188, 17),
   (153, 121)]
def czs : List Pauli :=
  [(214, 104), (206, 13), (59, 76), (17, 173),
   (121, 224)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 8 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(60, 7), (7, 59), (66, 12), (12, 78),
   (138, 25), (25, 147), (9, 6), (6, 15),
   (4, 26), (26, 30), (15, 30), (30, 17),
   (19, 21), (21, 6), (5, 29), (29, 24)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(45, 197), (95, 57), (90, 235), (155, 182),
   (181, 244)]
def czs' : List Pauli :=
  [(197, 232), (57, 102), (235, 177), (182, 45),
   (244, 65)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1), (6, 2), (14, 3),
   (3, 13), (77, 24), (24, 85)]
def vs : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 4), (2, 22),
   (20, 2), (135, 29), (154, 135)]
/-- Products of generators whose channel parts form 7 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 8 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 8 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (4249, 121)

theorem size : gens.length = 16 ∧ 13 + 7 - 16 = 4 := by decide +kernel
theorem small : allBelow 16 (fun i => decide ((gen i).1 < 2 ^ 20) &&
    decide ((gen i).2 < 2 ^ 20)) = true := by decide +kernel
theorem systematic : systematicB 8 gen = true := by decide +kernel
theorem columns : colsB 8 5 (fun i => tail 8 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 8
    (fun i => tail 5 (prod gen 8 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 8 5 (fun i => prod gen 8 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 20 16 gen = true := by decide +kernel
theorem ebits_check : pairsB 13 7 U V = true := by decide +kernel
theorem search : go 8 7 3 CX CZ 5 0 0 0 0 = true := by decide +kernel
theorem search' : go 8 7 4 CX' CZ' 5 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 20 16 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 8 (logical.1 % 2 ^ 8) (logical.2 % 2 ^ 8) ≠ logical) = true := by
  decide +kernel

/-- The 16 generators commute pairwise on the 20 qubits. -/
theorem commute (i : Nat) (hi : i < 16) (j : Nat) (hj : j < 16) :
    anti 20 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 8) (ht : t < 2 ^ 8)
    (h : prod gen 8 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 7 anticommuting pairs, so it needs 7 ebits. -/
theorem ebits (k : Nat) (hk : k < 7) (l : Nat) (hl : l < 7) :
    anti 13 (U k) (V l) = decide (k = l) ∧ anti 13 (U k) (U l) = false ∧
    anti 13 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 13) (h2 : e.2 < 2 ^ 13) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 16 → anti 20 e (gen i) = false) : 7 ≤ weight 13 e :=
  distance_of_check 13 7 8 5 7 3 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 13 ∧ logical.2 < 2 ^ 13 ∧ weight 13 logical = 7 ∧
    (∀ i, i < 16 → anti 20 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 8 → t < 2 ^ 8 → prod gen 8 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C13_4_7_7
