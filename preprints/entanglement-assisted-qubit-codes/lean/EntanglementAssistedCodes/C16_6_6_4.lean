import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[16,6,6;4]]. Qubits 0 to 15 go through the channel;
qubits 16 to 19 are the receiver's halves of 4 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000111123213
  0100000021112220
  0010000223113032
  0001000313103301
  0000100122120102
  0000010301131033
  0000001332121320
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C16_6_6_4

def gens : List Pauli :=
  [(120705, 47104), (178176, 28545), (3586, 160000), (28928, 98050),
   (417284, 54144), (250752, 298372), (112520, 144000), (144000, 99592),
   (730256, 166656), (101120, 634768), (712352, 182400), (247936, 595488),
   (472512, 27520), (93056, 286272)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(21, 108), (31, 86), (115, 92), (127, 0),
   (87, 113), (98, 15), (19, 75), (67, 102),
   (28, 53)]
def czs : List Pauli :=
  [(108, 121), (86, 73), (92, 47), (0, 127),
   (113, 38), (15, 109), (75, 88), (102, 37),
   (53, 41)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 7 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(108, 58), (58, 86), (79, 58), (58, 117),
   (111, 39), (39, 72), (20, 99), (99, 119),
   (43, 23), (23, 60), (86, 58), (58, 108),
   (90, 105), (105, 51)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(74, 92), (73, 63), (59, 20), (52, 99),
   (91, 51), (122, 111), (47, 72), (122, 113),
   (7, 113)]
def czs' : List Pauli :=
  [(92, 22), (63, 118), (20, 47), (99, 87),
   (51, 104), (111, 21), (72, 103), (113, 11),
   (113, 118)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (4, 1), (19, 1)]
def vs : List (Nat × Nat) :=
  [(0, 2), (2, 0), (1, 5), (1, 18)]
/-- Products of generators whose channel parts form 4 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 7 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 7 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (32796, 53)

theorem size : gens.length = 14 ∧ 16 + 4 - 14 = 6 := by decide +kernel
theorem small : allBelow 14 (fun i => decide ((gen i).1 < 2 ^ 20) &&
    decide ((gen i).2 < 2 ^ 20)) = true := by decide +kernel
theorem systematic : systematicB 7 gen = true := by decide +kernel
theorem columns : colsB 7 9 (fun i => tail 7 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 7
    (fun i => tail 9 (prod gen 7 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 7 9 (fun i => prod gen 7 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 20 14 gen = true := by decide +kernel
theorem ebits_check : pairsB 16 4 U V = true := by decide +kernel
theorem search : go 7 6 4 CX CZ 9 0 0 0 0 = true := by decide +kernel
theorem search' : go 7 6 4 CX' CZ' 9 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 20 14 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 7 (logical.1 % 2 ^ 7) (logical.2 % 2 ^ 7) ≠ logical) = true := by
  decide +kernel

/-- The 14 generators commute pairwise on the 20 qubits. -/
theorem commute (i : Nat) (hi : i < 14) (j : Nat) (hj : j < 14) :
    anti 20 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 7) (ht : t < 2 ^ 7)
    (h : prod gen 7 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 4 anticommuting pairs, so it needs 4 ebits. -/
theorem ebits (k : Nat) (hk : k < 4) (l : Nat) (hl : l < 4) :
    anti 16 (U k) (V l) = decide (k = l) ∧ anti 16 (U k) (U l) = false ∧
    anti 16 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 6 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 16) (h2 : e.2 < 2 ^ 16) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 14 → anti 20 e (gen i) = false) : 6 ≤ weight 16 e :=
  distance_of_check 16 4 7 9 6 4 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 6 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 6. -/
theorem distance_attained : logical.1 < 2 ^ 16 ∧ logical.2 < 2 ^ 16 ∧ weight 16 logical = 6 ∧
    (∀ i, i < 14 → anti 20 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 7 → t < 2 ^ 7 → prod gen 7 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C16_6_6_4
