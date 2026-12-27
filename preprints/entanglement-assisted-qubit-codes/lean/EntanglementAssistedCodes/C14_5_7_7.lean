import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[14,5,7;7]]. Qubits 0 to 13 go through the channel;
qubits 14 to 20 are the receiver's halves of 7 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  10000000302220
  01000000221023
  00100000212330
  00010000110221
  00001000320122
  00000100033212
  00000010122011
  00000001022203
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C14_5_7_7

def gens : List Pauli :=
  [(16641, 7424), (7424, 23553), (58370, 13056), (13056, 55042),
   (72196, 23808), (23808, 83716), (238344, 88064), (88064, 195336),
   (346384, 127744), (127744, 309776), (824864, 142848), (142848, 964640),
   (1487168, 984576), (984576, 1685312), (8320, 1224192), (1224192, 1216128)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(78, 23), (222, 242), (199, 229), (185, 173),
   (123, 31), (120, 178)]
def czs : List Pauli :=
  [(23, 89), (242, 44), (229, 34), (173, 20),
   (31, 100), (178, 202)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 8 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(93, 18), (18, 79), (183, 0), (0, 183),
   (22, 25), (25, 15), (41, 14), (14, 39),
   (34, 25), (25, 59), (6, 58), (58, 60),
   (60, 45), (45, 17), (32, 58), (58, 26)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(95, 84), (159, 169), (47, 72), (181, 252),
   (242, 181), (58, 224)]
def czs' : List Pauli :=
  [(84, 11), (169, 54), (72, 103), (252, 73),
   (181, 71), (224, 218)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0), (4, 1), (14, 5),
   (20, 6), (50, 13), (86, 32)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 3), (1, 5), (5, 11),
   (6, 18), (13, 63), (32, 118)]
/-- Products of generators whose channel parts form 7 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 8 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 8 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (8312, 178)

theorem size : gens.length = 16 ∧ 14 + 7 - 16 = 5 := by decide +kernel
theorem small : allBelow 16 (fun i => decide ((gen i).1 < 2 ^ 21) &&
    decide ((gen i).2 < 2 ^ 21)) = true := by decide +kernel
theorem systematic : systematicB 8 gen = true := by decide +kernel
theorem columns : colsB 8 6 (fun i => tail 8 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 8
    (fun i => tail 6 (prod gen 8 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 8 6 (fun i => prod gen 8 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 21 16 gen = true := by decide +kernel
theorem ebits_check : pairsB 14 7 U V = true := by decide +kernel
theorem search : go 8 7 3 CX CZ 6 0 0 0 0 = true := by decide +kernel
theorem search' : go 8 7 4 CX' CZ' 6 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 21 16 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 8 (logical.1 % 2 ^ 8) (logical.2 % 2 ^ 8) ≠ logical) = true := by
  decide +kernel

/-- The 16 generators commute pairwise on the 21 qubits. -/
theorem commute (i : Nat) (hi : i < 16) (j : Nat) (hj : j < 16) :
    anti 21 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 8) (ht : t < 2 ^ 8)
    (h : prod gen 8 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 7 anticommuting pairs, so it needs 7 ebits. -/
theorem ebits (k : Nat) (hk : k < 7) (l : Nat) (hl : l < 7) :
    anti 14 (U k) (V l) = decide (k = l) ∧ anti 14 (U k) (U l) = false ∧
    anti 14 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 14) (h2 : e.2 < 2 ^ 14) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 16 → anti 21 e (gen i) = false) : 7 ≤ weight 14 e :=
  distance_of_check 14 7 8 6 7 3 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 14 ∧ logical.2 < 2 ^ 14 ∧ weight 14 logical = 7 ∧
    (∀ i, i < 16 → anti 21 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 8 → t < 2 ^ 8 → prod gen 8 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C14_5_7_7
