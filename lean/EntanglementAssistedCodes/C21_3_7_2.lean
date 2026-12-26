import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[21,3,7;2]]. Qubits 0 to 20 go through the channel;
qubits 21 to 22 are the receiver's halves of 2 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000021331032100
  010000000031230223110
  001000000003113001232
  000100000003012311323
  000010000012013010332
  000001000013103110223
  000000100021320333011
  000000010030221233101
  000000001012102301333
  000000000130331022011
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C21_3_7_2

def gens : List Pauli :=
  [(2455553, 209920), (209920, 2509825), (7220226, 242688), (242688, 7182338),
   (2783236, 1853440), (1853440, 3551236), (3647496, 6080512), (6080512, 7036936),
   (2974736, 1853440), (1853440, 3222544), (7461920, 6047744), (6047744, 2987040),
   (3905600, 4436992), (4436992, 7875648), (7816320, 242688), (242688, 7663744),
   (4101376, 6080512), (6080512, 6446336), (3700224, 209920), (209920, 3883520)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(369, 707), (339, 316), (422, 707), (220, 707),
   (905, 316), (162, 458), (570, 707), (781, 707),
   (167, 316), (618, 316), (724, 316)]
def czs : List Pauli :=
  [(707, 946), (316, 111), (707, 869), (707, 543),
   (316, 693), (458, 360), (707, 249), (707, 462),
   (316, 411), (316, 854), (316, 1000)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 10 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(34, 1023), (1023, 989), (869, 654), (654, 491),
   (543, 654), (654, 145), (760, 1023), (1023, 263),
   (654, 316), (316, 946), (453, 316), (316, 249),
   (242, 316), (316, 462), (612, 369), (369, 789),
   (405, 707), (707, 854), (23, 369), (369, 358)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(175, 905), (858, 271), (969, 127), (99, 127),
   (437, 761), (562, 761), (867, 905), (119, 271),
   (987, 761), (401, 271), (671, 646)]
def czs' : List Pauli :=
  [(905, 806), (271, 597), (127, 950), (127, 28),
   (761, 844), (761, 203), (905, 234), (271, 376),
   (761, 290), (271, 158), (646, 25)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 3)]
/-- Products of generators whose channel parts form 2 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 10 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 10 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (32930, 458)

theorem size : gens.length = 20 ∧ 21 + 2 - 20 = 3 := by decide +kernel
theorem small : allBelow 20 (fun i => decide ((gen i).1 < 2 ^ 23) &&
    decide ((gen i).2 < 2 ^ 23)) = true := by decide +kernel
theorem systematic : systematicB 10 gen = true := by decide +kernel
theorem columns : colsB 10 11 (fun i => tail 10 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 10
    (fun i => tail 11 (prod gen 10 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 10 11 (fun i => prod gen 10 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 23 20 gen = true := by decide +kernel
theorem ebits_check : pairsB 21 2 U V = true := by decide +kernel
theorem search : go 10 7 4 CX CZ 11 0 0 0 0 = true := by decide +kernel
theorem search' : go 10 7 4 CX' CZ' 11 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 23 20 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 10 (logical.1 % 2 ^ 10) (logical.2 % 2 ^ 10) ≠ logical) = true := by
  decide +kernel

/-- The 20 generators commute pairwise on the 23 qubits. -/
theorem commute (i : Nat) (hi : i < 20) (j : Nat) (hj : j < 20) :
    anti 23 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 10) (ht : t < 2 ^ 10)
    (h : prod gen 10 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 2 anticommuting pairs, so it needs 2 ebits. -/
theorem ebits (k : Nat) (hk : k < 2) (l : Nat) (hl : l < 2) :
    anti 21 (U k) (V l) = decide (k = l) ∧ anti 21 (U k) (U l) = false ∧
    anti 21 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 21) (h2 : e.2 < 2 ^ 21) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 20 → anti 23 e (gen i) = false) : 7 ≤ weight 21 e :=
  distance_of_check 21 2 10 11 7 4 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 21 ∧ logical.2 < 2 ^ 21 ∧ weight 21 logical = 7 ∧
    (∀ i, i < 20 → anti 23 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 10 → t < 2 ^ 10 → prod gen 10 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C21_3_7_2
