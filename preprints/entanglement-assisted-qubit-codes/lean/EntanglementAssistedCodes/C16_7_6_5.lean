import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[16,7,6;5]]. Qubits 0 to 15 go through the channel;
qubits 16 to 20 are the receiver's halves of 5 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000011133011
  0100000100132312
  0010000131110310
  0001000102302210
  0000100032013211
  0000010211312311
  0000001210003212
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C16_7_6_5

def gens : List Pauli :=
  [(122625, 6144), (202752, 50945), (420994, 47104), (636928, 54402),
   (225156, 270592), (139520, 806532), (17544, 79360), (79360, 160392),
   (1693968, 471808), (799488, 1960464), (2092832, 472192), (341120, 1956768),
   (151872, 372864), (45184, 975296)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(110, 96), (97, 20), (61, 24), (7, 40),
   (52, 3), (42, 123), (88, 126), (127, 0),
   (115, 66)]
def czs : List Pauli :=
  [(96, 14), (20, 117), (24, 37), (40, 47),
   (3, 55), (123, 81), (126, 38), (0, 127),
   (66, 49)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 7 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(126, 83), (83, 45), (120, 75), (75, 51),
   (77, 89), (89, 20), (18, 27), (27, 9),
   (60, 29), (29, 33), (110, 125), (125, 19),
   (116, 58), (58, 78)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(59, 63), (98, 75), (69, 48), (73, 126),
   (38, 125), (19, 96), (64, 39), (122, 86),
   (37, 86)]
def czs' : List Pauli :=
  [(63, 4), (75, 41), (48, 117), (126, 55),
   (125, 91), (96, 115), (39, 103), (86, 44),
   (86, 115)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (1, 1), (3, 1), (1, 2),
   (29, 11)]
def vs : List (Nat × Nat) :=
  [(8, 0), (1, 8), (4, 1), (5, 4),
   (11, 22)]
/-- Products of generators whose channel parts form 5 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 7 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 7 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (32883, 66)

theorem size : gens.length = 14 ∧ 16 + 5 - 14 = 7 := by decide +kernel
theorem small : allBelow 14 (fun i => decide ((gen i).1 < 2 ^ 21) &&
    decide ((gen i).2 < 2 ^ 21)) = true := by decide +kernel
theorem systematic : systematicB 7 gen = true := by decide +kernel
theorem columns : colsB 7 9 (fun i => tail 7 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 7
    (fun i => tail 9 (prod gen 7 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 7 9 (fun i => prod gen 7 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 21 14 gen = true := by decide +kernel
theorem ebits_check : pairsB 16 5 U V = true := by decide +kernel
theorem search : go 7 6 4 CX CZ 9 0 0 0 0 = true := by decide +kernel
theorem search' : go 7 6 4 CX' CZ' 9 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 21 14 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 7 (logical.1 % 2 ^ 7) (logical.2 % 2 ^ 7) ≠ logical) = true := by
  decide +kernel

/-- The 14 generators commute pairwise on the 21 qubits. -/
theorem commute (i : Nat) (hi : i < 14) (j : Nat) (hj : j < 14) :
    anti 21 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 7) (ht : t < 2 ^ 7)
    (h : prod gen 7 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 5 anticommuting pairs, so it needs 5 ebits. -/
theorem ebits (k : Nat) (hk : k < 5) (l : Nat) (hl : l < 5) :
    anti 16 (U k) (V l) = decide (k = l) ∧ anti 16 (U k) (U l) = false ∧
    anti 16 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 6 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 16) (h2 : e.2 < 2 ^ 16) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 14 → anti 21 e (gen i) = false) : 6 ≤ weight 16 e :=
  distance_of_check 16 5 7 9 6 4 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 6 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 6. -/
theorem distance_attained : logical.1 < 2 ^ 16 ∧ logical.2 < 2 ^ 16 ∧ weight 16 logical = 6 ∧
    (∀ i, i < 14 → anti 21 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 7 → t < 2 ^ 7 → prod gen 7 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C16_7_6_5
