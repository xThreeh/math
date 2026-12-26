import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[20,4,9;8]]. Qubits 0 to 19 go through the channel;
qubits 20 to 27 are the receiver's halves of 8 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  10000000000000210313
  01000000000021122102
  00100000000031312212
  00010000000010131310
  00001000000022001311
  00000100000013032011
  00000010000013000110
  00000001000011303011
  00000000100033220210
  00000000010002221212
  00000000001003231112
  00000000000102112311
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C20_4_9_8

def gens : List Pauli :=
  [(1998849, 671744), (2768896, 311297), (6447106, 626688), (12161024, 782338),
   (323588, 1789952), (1789952, 4169732), (22532104, 163840), (10649600, 17125384),
   (6225936, 9580544), (3289088, 8204304), (61648928, 16883712), (99721216, 856096),
   (3551296, 66068480), (31465472, 128323648), (247296128, 132202496), (53559296, 228339840),
   (110375168, 199421952), (184741888, 261538048), (46465536, 203087872), (207282176, 171958784),
   (184001536, 228122624), (231268352, 58672128), (177129472, 109256704), (71507968, 206432256)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(250, 278), (2710, 3952), (3851, 1925), (2823, 1834),
   (3646, 2214), (1862, 2845), (4093, 0), (3766, 1543)]
def czs : List Pauli :=
  [(278, 492), (3952, 1510), (1925, 2190), (1834, 3117),
   (2214, 1688), (2845, 3163), (0, 4093), (1543, 2225)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 12 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(279, 40), (40, 319), (699, 22), (22, 685),
   (1093, 33), (33, 1124), (2152, 48), (48, 2136),
   (50, 110), (110, 92), (189, 91), (91, 230),
   (113, 143), (143, 254), (230, 19), (19, 245),
   (240, 113), (113, 129), (127, 218), (218, 165),
   (235, 9), (9, 226), (155, 189), (189, 38)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(899, 3556), (3169, 754), (2807, 2130), (91, 3697),
   (217, 2986), (3815, 2333), (1276, 816), (2018, 2624)]
def czs' : List Pauli :=
  [(3556, 3687), (754, 3731), (2130, 677), (3697, 3626),
   (2986, 2931), (2333, 2042), (816, 1996), (2624, 3490)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (2, 1), (1, 3),
   (11, 1), (43, 9), (9, 34), (170, 126)]
def vs : List (Nat × Nat) :=
  [(4, 0), (5, 4), (0, 21), (23, 1),
   (1, 10), (86, 27), (77, 86), (126, 212)]
/-- Products of generators whose channel parts form 8 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 12 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 12 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (131393, 789585)

theorem size : gens.length = 24 ∧ 20 + 8 - 24 = 4 := by decide +kernel
theorem small : allBelow 24 (fun i => decide ((gen i).1 < 2 ^ 28) &&
    decide ((gen i).2 < 2 ^ 28)) = true := by decide +kernel
theorem systematic : systematicB 12 gen = true := by decide +kernel
theorem columns : colsB 12 8 (fun i => tail 12 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 12
    (fun i => tail 8 (prod gen 12 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 12 8 (fun i => prod gen 12 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 28 24 gen = true := by decide +kernel
theorem ebits_check : pairsB 20 8 U V = true := by decide +kernel
theorem search : go 12 9 4 CX CZ 8 0 0 0 0 = true := by decide +kernel
theorem search' : go 12 9 5 CX' CZ' 8 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 28 24 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 12 (logical.1 % 2 ^ 12) (logical.2 % 2 ^ 12) ≠ logical) = true := by
  decide +kernel

/-- The 24 generators commute pairwise on the 28 qubits. -/
theorem commute (i : Nat) (hi : i < 24) (j : Nat) (hj : j < 24) :
    anti 28 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 12) (ht : t < 2 ^ 12)
    (h : prod gen 12 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 8 anticommuting pairs, so it needs 8 ebits. -/
theorem ebits (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 8) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 9 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 24 → anti 28 e (gen i) = false) : 9 ≤ weight 20 e :=
  distance_of_check 20 8 12 8 9 4 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 9 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 9. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 9 ∧
    (∀ i, i < 24 → anti 28 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 12 → t < 2 ^ 12 → prod gen 12 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C20_4_9_8
