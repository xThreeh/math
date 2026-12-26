import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[10,3,5;3]]. Qubits 0 to 9 go through the channel;
qubits 10 to 12 are the receiver's halves of 3 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000022011
  0100032201
  0010022323
  0001013230
  0000130232
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C10_3_5_3

def gens : List Pauli :=
  [(1793, 96), (96, 1889), (546, 1248), (1248, 1730),
   (3716, 992), (992, 3428), (4456, 3520), (3520, 7336),
   (7472, 8096), (8096, 656)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(13, 23), (7, 15), (26, 30), (5, 28),
   (19, 20)]
def czs : List Pauli :=
  [(23, 26), (15, 8), (30, 4), (28, 25),
   (20, 7)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 5 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(13, 23), (23, 26), (22, 8), (8, 30),
   (15, 13), (13, 2), (3, 21), (21, 22),
   (29, 17), (17, 12)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(0, 29), (15, 1), (26, 13), (19, 6),
   (11, 25)]
def czs' : List Pauli :=
  [(29, 29), (1, 14), (13, 23), (6, 21),
   (25, 18)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (5, 0), (8, 4)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 5), (4, 12)]
/-- Products of generators whose channel parts form 3 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 5 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 5 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (531, 20)

theorem size : gens.length = 10 ∧ 10 + 3 - 10 = 3 := by decide +kernel
theorem small : allBelow 10 (fun i => decide ((gen i).1 < 2 ^ 13) &&
    decide ((gen i).2 < 2 ^ 13)) = true := by decide +kernel
theorem systematic : systematicB 5 gen = true := by decide +kernel
theorem columns : colsB 5 5 (fun i => tail 5 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 5
    (fun i => tail 5 (prod gen 5 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 5 5 (fun i => prod gen 5 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 13 10 gen = true := by decide +kernel
theorem ebits_check : pairsB 10 3 U V = true := by decide +kernel
theorem search : go 5 5 2 CX CZ 5 0 0 0 0 = true := by decide +kernel
theorem search' : go 5 5 3 CX' CZ' 5 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 13 10 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 5 (logical.1 % 2 ^ 5) (logical.2 % 2 ^ 5) ≠ logical) = true := by
  decide +kernel

/-- The 10 generators commute pairwise on the 13 qubits. -/
theorem commute (i : Nat) (hi : i < 10) (j : Nat) (hj : j < 10) :
    anti 13 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 5) (ht : t < 2 ^ 5)
    (h : prod gen 5 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 3 anticommuting pairs, so it needs 3 ebits. -/
theorem ebits (k : Nat) (hk : k < 3) (l : Nat) (hl : l < 3) :
    anti 10 (U k) (V l) = decide (k = l) ∧ anti 10 (U k) (U l) = false ∧
    anti 10 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 5 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 10) (h2 : e.2 < 2 ^ 10) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 10 → anti 13 e (gen i) = false) : 5 ≤ weight 10 e :=
  distance_of_check 10 3 5 5 5 2 3 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 5 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 5. -/
theorem distance_attained : logical.1 < 2 ^ 10 ∧ logical.2 < 2 ^ 10 ∧ weight 10 logical = 5 ∧
    (∀ i, i < 10 → anti 13 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 5 → t < 2 ^ 5 → prod gen 5 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C10_3_5_3
