import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[18,9,5;3]]. Qubits 0 to 17 go through the channel;
qubits 18 to 20 are the receiver's halves of 3 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000321130113022
  010000012311233300
  001000233213013212
  000100331321212111
  000010200101311220
  000001120312320201
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C18_9_5_3

def gens : List Pauli :=
  [(292673, 214208), (214208, 471937), (585346, 62208), (1110784, 7554),
   (93572, 183232), (183232, 239172), (764872, 284352), (1332928, 523528),
   (293392, 888896), (364608, 1698384), (136800, 572032), (47744, 1748192)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(52, 29), (35, 45), (11, 6), (21, 46),
   (46, 9), (58, 36), (11, 58), (61, 34),
   (24, 15), (60, 54), (29, 17), (45, 5)]
def czs : List Pauli :=
  [(29, 41), (45, 14), (6, 13), (46, 59),
   (9, 39), (36, 30), (58, 49), (34, 31),
   (15, 23), (54, 10), (17, 12), (5, 40)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 6 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(27, 43), (43, 48), (36, 43), (43, 15),
   (45, 23), (23, 58), (57, 37), (37, 28),
   (55, 12), (12, 59), (30, 8), (8, 22)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(18, 15), (54, 7), (42, 28), (30, 51),
   (61, 4), (21, 11), (38, 44), (26, 27),
   (33, 60), (38, 35), (43, 19), (23, 19)]
def czs' : List Pauli :=
  [(15, 29), (7, 49), (28, 54), (51, 45),
   (4, 57), (11, 30), (44, 10), (27, 1),
   (60, 29), (35, 5), (19, 56), (19, 4)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (0, 2)]
def vs : List (Nat × Nat) :=
  [(0, 1), (17, 1), (16, 17)]
/-- Products of generators whose channel parts form 3 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 6 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 6 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (131117, 5)

theorem size : gens.length = 12 ∧ 18 + 3 - 12 = 9 := by decide +kernel
theorem small : allBelow 12 (fun i => decide ((gen i).1 < 2 ^ 21) &&
    decide ((gen i).2 < 2 ^ 21)) = true := by decide +kernel
theorem systematic : systematicB 6 gen = true := by decide +kernel
theorem columns : colsB 6 12 (fun i => tail 6 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 6
    (fun i => tail 12 (prod gen 6 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 6 12 (fun i => prod gen 6 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 21 12 gen = true := by decide +kernel
theorem ebits_check : pairsB 18 3 U V = true := by decide +kernel
theorem search : go 6 5 5 CX CZ 12 0 0 0 0 = true := by decide +kernel
theorem search' : go 6 5 6 CX' CZ' 12 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 21 12 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 6 (logical.1 % 2 ^ 6) (logical.2 % 2 ^ 6) ≠ logical) = true := by
  decide +kernel

/-- The 12 generators commute pairwise on the 21 qubits. -/
theorem commute (i : Nat) (hi : i < 12) (j : Nat) (hj : j < 12) :
    anti 21 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 6) (ht : t < 2 ^ 6)
    (h : prod gen 6 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 3 anticommuting pairs, so it needs 3 ebits. -/
theorem ebits (k : Nat) (hk : k < 3) (l : Nat) (hl : l < 3) :
    anti 18 (U k) (V l) = decide (k = l) ∧ anti 18 (U k) (U l) = false ∧
    anti 18 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 5 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 18) (h2 : e.2 < 2 ^ 18) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 12 → anti 21 e (gen i) = false) : 5 ≤ weight 18 e :=
  distance_of_check 18 3 6 12 5 5 6 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 5 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 5. -/
theorem distance_attained : logical.1 < 2 ^ 18 ∧ logical.2 < 2 ^ 18 ∧ weight 18 logical = 5 ∧
    (∀ i, i < 12 → anti 21 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 6 → t < 2 ^ 6 → prod gen 6 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C18_9_5_3
