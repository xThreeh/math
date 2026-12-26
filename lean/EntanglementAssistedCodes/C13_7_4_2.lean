import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[13,7,4;2]]. Qubits 0 to 12 go through the channel;
qubits 13 to 14 are the receiver's halves of 2 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000101231322
  0100330110322
  0010132021013
  0001032323301
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C13_7_4_2

def gens : List Pauli :=
  [(10065, 7552), (7552, 15057), (26034, 15408), (15408, 22914),
   (6708, 4448), (4448, 2900), (22184, 10208), (10208, 29000)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(5, 2), (0, 14), (13, 12), (3, 9),
   (14, 13), (5, 8), (0, 11), (7, 3),
   (11, 7)]
def czs : List Pauli :=
  [(2, 7), (14, 14), (12, 1), (9, 10),
   (13, 3), (8, 13), (11, 11), (3, 4),
   (7, 12)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 4 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(3, 0), (0, 3), (10, 12), (12, 6),
   (3, 13), (13, 14), (13, 9), (9, 4)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(1, 12), (7, 0), (14, 6), (4, 14),
   (15, 13), (8, 5), (3, 6), (4, 11),
   (9, 7)]
def czs' : List Pauli :=
  [(12, 13), (0, 7), (6, 8), (14, 10),
   (13, 2), (5, 13), (6, 5), (11, 15),
   (7, 14)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1)]
def vs : List (Nat × Nat) :=
  [(0, 1), (1, 2)]
/-- Products of generators whose channel parts form 2 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 4 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 4 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (2055, 3)

theorem size : gens.length = 8 ∧ 13 + 2 - 8 = 7 := by decide +kernel
theorem small : allBelow 8 (fun i => decide ((gen i).1 < 2 ^ 15) &&
    decide ((gen i).2 < 2 ^ 15)) = true := by decide +kernel
theorem systematic : systematicB 4 gen = true := by decide +kernel
theorem columns : colsB 4 9 (fun i => tail 4 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 4
    (fun i => tail 9 (prod gen 4 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 4 9 (fun i => prod gen 4 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 15 8 gen = true := by decide +kernel
theorem ebits_check : pairsB 13 2 U V = true := by decide +kernel
theorem search : go 4 4 4 CX CZ 9 0 0 0 0 = true := by decide +kernel
theorem search' : go 4 4 5 CX' CZ' 9 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 15 8 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 4 (logical.1 % 2 ^ 4) (logical.2 % 2 ^ 4) ≠ logical) = true := by
  decide +kernel

/-- The 8 generators commute pairwise on the 15 qubits. -/
theorem commute (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
    anti 15 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 4) (ht : t < 2 ^ 4)
    (h : prod gen 4 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 2 anticommuting pairs, so it needs 2 ebits. -/
theorem ebits (k : Nat) (hk : k < 2) (l : Nat) (hl : l < 2) :
    anti 13 (U k) (V l) = decide (k = l) ∧ anti 13 (U k) (U l) = false ∧
    anti 13 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 4 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 13) (h2 : e.2 < 2 ^ 13) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 8 → anti 15 e (gen i) = false) : 4 ≤ weight 13 e :=
  distance_of_check 13 2 4 9 4 4 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 4 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 4. -/
theorem distance_attained : logical.1 < 2 ^ 13 ∧ logical.2 < 2 ^ 13 ∧ weight 13 logical = 4 ∧
    (∀ i, i < 8 → anti 15 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 4 → t < 2 ^ 4 → prod gen 4 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C13_7_4_2
