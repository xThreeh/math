import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[12,5,4;1]]. Qubits 0 to 11 go through the channel;
qubits 12 to 12 are the receiver's halves of 1 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100031132033
  010031211220
  001003220223
  000130013321
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C12_5_4_1

def gens : List Pauli :=
  [(3313, 3472), (3472, 353), (434, 1616), (1616, 2018),
   (6180, 3808), (3808, 5828), (2968, 5904), (5904, 7304)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(0, 11), (3, 4), (7, 6), (14, 5),
   (3, 9), (6, 14), (14, 15), (8, 5)]
def czs : List Pauli :=
  [(11, 11), (4, 7), (6, 1), (5, 11),
   (9, 10), (14, 8), (15, 1), (5, 13)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 4 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(11, 8), (8, 3), (10, 6), (6, 12),
   (11, 15), (15, 4), (8, 5), (5, 13)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(9, 12), (1, 6), (14, 14), (10, 5),
   (15, 13), (6, 10), (14, 3), (7, 8)]
def czs' : List Pauli :=
  [(12, 5), (6, 7), (14, 0), (5, 15),
   (13, 2), (10, 12), (3, 13), (8, 15)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(4, 0)]
def vs : List (Nat × Nat) :=
  [(0, 4)]
/-- Products of generators whose channel parts form 1 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 4 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 4 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (2056, 5)

theorem size : gens.length = 8 ∧ 12 + 1 - 8 = 5 := by decide +kernel
theorem small : allBelow 8 (fun i => decide ((gen i).1 < 2 ^ 13) &&
    decide ((gen i).2 < 2 ^ 13)) = true := by decide +kernel
theorem systematic : systematicB 4 gen = true := by decide +kernel
theorem columns : colsB 4 8 (fun i => tail 4 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 4
    (fun i => tail 8 (prod gen 4 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 4 8 (fun i => prod gen 4 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 13 8 gen = true := by decide +kernel
theorem ebits_check : pairsB 12 1 U V = true := by decide +kernel
theorem search : go 4 4 4 CX CZ 8 0 0 0 0 = true := by decide +kernel
theorem search' : go 4 4 4 CX' CZ' 8 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 13 8 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 4 (logical.1 % 2 ^ 4) (logical.2 % 2 ^ 4) ≠ logical) = true := by
  decide +kernel

/-- The 8 generators commute pairwise on the 13 qubits. -/
theorem commute (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
    anti 13 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 4) (ht : t < 2 ^ 4)
    (h : prod gen 4 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 1 anticommuting pairs, so it needs 1 ebits. -/
theorem ebits (k : Nat) (hk : k < 1) (l : Nat) (hl : l < 1) :
    anti 12 (U k) (V l) = decide (k = l) ∧ anti 12 (U k) (U l) = false ∧
    anti 12 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 4 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 12) (h2 : e.2 < 2 ^ 12) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 8 → anti 13 e (gen i) = false) : 4 ≤ weight 12 e :=
  distance_of_check 12 1 4 8 4 4 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 4 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 4. -/
theorem distance_attained : logical.1 < 2 ^ 12 ∧ logical.2 < 2 ^ 12 ∧ weight 12 logical = 4 ∧
    (∀ i, i < 8 → anti 13 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 4 → t < 2 ^ 4 → prod gen 4 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C12_5_4_1
