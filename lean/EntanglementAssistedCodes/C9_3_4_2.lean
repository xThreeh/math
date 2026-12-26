import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[9,3,4;2]]. Qubits 0 to 8 go through the channel;
qubits 9 to 10 are the receiver's halves of 2 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100030231
  010011101
  001002222
  000121023
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C9_3_4_2

def gens : List Pauli :=
  [(913, 208), (208, 833), (1394, 0), (0, 1394),
   (4, 1504), (1504, 1508), (808, 912), (912, 184)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(10, 9), (14, 4), (7, 5), (12, 13),
   (7, 12)]
def czs : List Pauli :=
  [(9, 3), (4, 10), (5, 2), (13, 1),
   (12, 11)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 4 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(6, 9), (9, 15), (15, 8), (8, 7),
   (6, 4), (4, 2), (11, 1), (1, 10)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(3, 9), (15, 0), (3, 4), (9, 3),
   (12, 3)]
def czs' : List Pauli :=
  [(9, 10), (0, 15), (4, 7), (3, 10),
   (3, 15)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 2)]
/-- Products of generators whose channel parts form 2 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 4 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 4 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (140, 13)

theorem size : gens.length = 8 ∧ 9 + 2 - 8 = 3 := by decide +kernel
theorem small : allBelow 8 (fun i => decide ((gen i).1 < 2 ^ 11) &&
    decide ((gen i).2 < 2 ^ 11)) = true := by decide +kernel
theorem systematic : systematicB 4 gen = true := by decide +kernel
theorem columns : colsB 4 5 (fun i => tail 4 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 4
    (fun i => tail 5 (prod gen 4 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 4 5 (fun i => prod gen 4 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 11 8 gen = true := by decide +kernel
theorem ebits_check : pairsB 9 2 U V = true := by decide +kernel
theorem search : go 4 4 2 CX CZ 5 0 0 0 0 = true := by decide +kernel
theorem search' : go 4 4 3 CX' CZ' 5 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 11 8 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 4 (logical.1 % 2 ^ 4) (logical.2 % 2 ^ 4) ≠ logical) = true := by
  decide +kernel

/-- The 8 generators commute pairwise on the 11 qubits. -/
theorem commute (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
    anti 11 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 4) (ht : t < 2 ^ 4)
    (h : prod gen 4 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 2 anticommuting pairs, so it needs 2 ebits. -/
theorem ebits (k : Nat) (hk : k < 2) (l : Nat) (hl : l < 2) :
    anti 9 (U k) (V l) = decide (k = l) ∧ anti 9 (U k) (U l) = false ∧
    anti 9 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 4 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 9) (h2 : e.2 < 2 ^ 9) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 8 → anti 11 e (gen i) = false) : 4 ≤ weight 9 e :=
  distance_of_check 9 2 4 5 4 2 3 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 4 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 4. -/
theorem distance_attained : logical.1 < 2 ^ 9 ∧ logical.2 < 2 ^ 9 ∧ weight 9 logical = 4 ∧
    (∀ i, i < 8 → anti 11 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 4 → t < 2 ^ 4 → prod gen 4 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C9_3_4_2
