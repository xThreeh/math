import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[13,3,7;6]]. Qubits 0 to 12 go through the channel;
qubits 13 to 18 are the receiver's halves of 6 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000002221
  0100000011323
  0010000001210
  0001000020133
  0000100033101
  0000010020011
  0000001013220
  0000000121022
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C13_3_7_6

def gens : List Pauli :=
  [(12289, 3584), (3584, 15873), (30466, 15360), (15360, 19202),
   (59908, 17408), (82944, 11780), (7176, 47360), (14592, 107784),
   (202512, 768), (99072, 136208), (268320, 106752), (8448, 342304),
   (181056, 519680), (486912, 339264), (82560, 334080), (366848, 318336)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(234, 184), (135, 81), (93, 71), (231, 203),
   (177, 138)]
def czs : List Pauli :=
  [(184, 82), (81, 214), (71, 26), (203, 44),
   (138, 59)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 8 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(55, 30), (30, 41), (75, 6), (6, 77),
   (154, 28), (28, 134), (0, 14), (14, 14),
   (4, 27), (27, 31), (15, 23), (23, 24),
   (23, 3), (3, 20), (14, 19), (19, 29)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(147, 240), (28, 251), (222, 47), (187, 29),
   (240, 181)]
def czs' : List Pauli :=
  [(240, 99), (251, 231), (47, 241), (29, 166),
   (181, 69)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1), (7, 3), (3, 4),
   (19, 4), (33, 8)]
def vs : List (Nat × Nat) :=
  [(0, 1), (1, 2), (8, 1), (9, 8),
   (4, 23), (8, 41)]
/-- Products of generators whose channel parts form 6 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 8 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 8 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (4273, 138)

theorem size : gens.length = 16 ∧ 13 + 6 - 16 = 3 := by decide +kernel
theorem small : allBelow 16 (fun i => decide ((gen i).1 < 2 ^ 19) &&
    decide ((gen i).2 < 2 ^ 19)) = true := by decide +kernel
theorem systematic : systematicB 8 gen = true := by decide +kernel
theorem columns : colsB 8 5 (fun i => tail 8 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 8
    (fun i => tail 5 (prod gen 8 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 8 5 (fun i => prod gen 8 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 19 16 gen = true := by decide +kernel
theorem ebits_check : pairsB 13 6 U V = true := by decide +kernel
theorem search : go 8 7 3 CX CZ 5 0 0 0 0 = true := by decide +kernel
theorem search' : go 8 7 4 CX' CZ' 5 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 19 16 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 8 (logical.1 % 2 ^ 8) (logical.2 % 2 ^ 8) ≠ logical) = true := by
  decide +kernel

/-- The 16 generators commute pairwise on the 19 qubits. -/
theorem commute (i : Nat) (hi : i < 16) (j : Nat) (hj : j < 16) :
    anti 19 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 8) (ht : t < 2 ^ 8)
    (h : prod gen 8 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 6 anticommuting pairs, so it needs 6 ebits. -/
theorem ebits (k : Nat) (hk : k < 6) (l : Nat) (hl : l < 6) :
    anti 13 (U k) (V l) = decide (k = l) ∧ anti 13 (U k) (U l) = false ∧
    anti 13 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 13) (h2 : e.2 < 2 ^ 13) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 16 → anti 19 e (gen i) = false) : 7 ≤ weight 13 e :=
  distance_of_check 13 6 8 5 7 3 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 13 ∧ logical.2 < 2 ^ 13 ∧ weight 13 logical = 7 ∧
    (∀ i, i < 16 → anti 19 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 8 → t < 2 ^ 8 → prod gen 8 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C13_3_7_6
