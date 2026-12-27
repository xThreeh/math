import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[16,5,8;9]]. Qubits 0 to 15 go through the channel;
qubits 16 to 24 are the receiver's halves of 9 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000000103022
  0100000000201202
  0010000000233332
  0001000000223223
  0000100000310330
  0000010000000313
  0000001000211000
  0000000100223320
  0000000010131013
  0000000001111101
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C16_5_8_9

def gens : List Pauli :=
  [(70657, 53248), (53248, 115713), (200706, 41984), (304128, 111618),
   (161796, 326656), (64512, 164868), (692232, 326656), (1113088, 158728),
   (617488, 1336320), (287744, 722960), (3399712, 1351680), (6856704, 737312),
   (16390208, 1049600), (22807552, 531520), (405632, 3898368), (3767296, 5721216),
   (8183040, 20154368), (8226816, 13587712), (4767232, 5373952), (6422528, 7257600)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(975, 222), (728, 396), (834, 141), (522, 190),
   (425, 157), (519, 303)]
def czs : List Pauli :=
  [(222, 785), (396, 852), (141, 975), (190, 692),
   (157, 308), (303, 808)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 10 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(110, 0), (0, 110), (146, 55), (55, 165),
   (286, 21), (21, 267), (517, 13), (13, 520),
   (24, 42), (42, 50), (57, 12), (12, 53),
   (61, 62), (62, 3), (56, 22), (22, 46),
   (44, 25), (25, 53), (33, 3), (3, 34)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(358, 782), (725, 722), (419, 238), (141, 376),
   (304, 454), (947, 82)]
def czs' : List Pauli :=
  [(782, 616), (722, 7), (238, 333), (376, 501),
   (454, 246), (82, 993)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0), (0, 3), (12, 0),
   (0, 12), (63, 12), (51, 63), (89, 63),
   (63, 102)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 4), (7, 0), (0, 22),
   (26, 0), (153, 16), (47, 133), (41, 426),
   (387, 41)]
/-- Products of generators whose channel parts form 9 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 10 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 10 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (33287, 303)

theorem size : gens.length = 20 ∧ 16 + 9 - 20 = 5 := by decide +kernel
theorem small : allBelow 20 (fun i => decide ((gen i).1 < 2 ^ 25) &&
    decide ((gen i).2 < 2 ^ 25)) = true := by decide +kernel
theorem systematic : systematicB 10 gen = true := by decide +kernel
theorem columns : colsB 10 6 (fun i => tail 10 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 10
    (fun i => tail 6 (prod gen 10 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 10 6 (fun i => prod gen 10 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 25 20 gen = true := by decide +kernel
theorem ebits_check : pairsB 16 9 U V = true := by decide +kernel
theorem search : go 10 8 4 CX CZ 6 0 0 0 0 = true := by decide +kernel
theorem search' : go 10 8 4 CX' CZ' 6 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 25 20 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 10 (logical.1 % 2 ^ 10) (logical.2 % 2 ^ 10) ≠ logical) = true := by
  decide +kernel

/-- The 20 generators commute pairwise on the 25 qubits. -/
theorem commute (i : Nat) (hi : i < 20) (j : Nat) (hj : j < 20) :
    anti 25 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 10) (ht : t < 2 ^ 10)
    (h : prod gen 10 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 9 anticommuting pairs, so it needs 9 ebits. -/
theorem ebits (k : Nat) (hk : k < 9) (l : Nat) (hl : l < 9) :
    anti 16 (U k) (V l) = decide (k = l) ∧ anti 16 (U k) (U l) = false ∧
    anti 16 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 8 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 16) (h2 : e.2 < 2 ^ 16) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 20 → anti 25 e (gen i) = false) : 8 ≤ weight 16 e :=
  distance_of_check 16 9 10 6 8 4 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 8 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 8. -/
theorem distance_attained : logical.1 < 2 ^ 16 ∧ logical.2 < 2 ^ 16 ∧ weight 16 logical = 8 ∧
    (∀ i, i < 20 → anti 25 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 10 → t < 2 ^ 10 → prod gen 10 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C16_5_8_9
