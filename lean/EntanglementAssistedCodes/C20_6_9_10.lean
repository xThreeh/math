import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[20,6,9;10]]. Qubits 0 to 19 go through the channel;
qubits 20 to 29 are the receiver's halves of 10 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  10000000000031101220
  01000000000001103322
  00100000000011122211
  00010000000022130130
  00001000000002230111
  00000100000011200213
  00000010000021212111
  00000001000031320210
  00000000100002113120
  00000000010011121122
  00000000001003202113
  00000000000122111112
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C20_6_9_10

def gens : List Pauli :=
  [(1142785, 397312), (397312, 1531905), (2318338, 983040), (983040, 2908162),
   (5009412, 1277952), (9666560, 2093060), (32948232, 2404352), (6598656, 17985544),
   (950288, 10543104), (2154496, 7233552), (41693216, 31080448), (26886144, 61239328),
   (101621824, 61952000), (53563392, 92270656), (135557248, 65196032), (52613120, 196518016),
   (287555840, 123019264), (655695872, 116842752), (244544000, 583827456), (46956544, 480244224),
   (335422464, 1037656064), (760832000, 782713856), (779601920, 608710656), (881340416, 452982784)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(2668, 2249), (3071, 3352), (3967, 1264), (3012, 668),
   (3653, 1350), (4093, 167), (4087, 779), (2646, 3618)]
def czs : List Pauli :=
  [(2249, 677), (3352, 1767), (1264, 2959), (668, 2392),
   (1350, 2819), (167, 3930), (779, 3324), (3618, 1140)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 12 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(340, 95), (95, 267), (741, 160), (160, 581),
   (1260, 46), (46, 1218), (2230, 252), (252, 2122),
   (171, 194), (194, 105), (245, 230), (230, 19),
   (54, 181), (181, 131), (174, 254), (254, 80),
   (179, 127), (127, 204), (51, 205), (205, 254),
   (172, 213), (213, 121), (140, 38), (38, 170)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(1139, 1857), (2669, 2485), (770, 4077), (3865, 909),
   (1696, 1481), (3600, 2542), (1950, 1977), (2884, 1786)]
def czs' : List Pauli :=
  [(1857, 818), (2485, 984), (4077, 3311), (909, 3220),
   (1481, 873), (2542, 2046), (1977, 39), (1786, 3518)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (4, 1), (1, 5),
   (14, 6), (51, 24), (125, 58), (141, 49),
   (298, 113), (113, 347)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (2, 18), (16, 2),
   (6, 8), (24, 43), (58, 71), (49, 188),
   (45, 740), (713, 45)]
/-- Products of generators whose channel parts form 10 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 12 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 12 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (526934, 3618)

theorem size : gens.length = 24 ∧ 20 + 10 - 24 = 6 := by decide +kernel
theorem small : allBelow 24 (fun i => decide ((gen i).1 < 2 ^ 30) &&
    decide ((gen i).2 < 2 ^ 30)) = true := by decide +kernel
theorem systematic : systematicB 12 gen = true := by decide +kernel
theorem columns : colsB 12 8 (fun i => tail 12 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 12
    (fun i => tail 8 (prod gen 12 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 12 8 (fun i => prod gen 12 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 30 24 gen = true := by decide +kernel
theorem ebits_check : pairsB 20 10 U V = true := by decide +kernel
theorem search : go 12 9 4 CX CZ 8 0 0 0 0 = true := by decide +kernel
theorem search' : go 12 9 5 CX' CZ' 8 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 30 24 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 12 (logical.1 % 2 ^ 12) (logical.2 % 2 ^ 12) ≠ logical) = true := by
  decide +kernel

/-- The 24 generators commute pairwise on the 30 qubits. -/
theorem commute (i : Nat) (hi : i < 24) (j : Nat) (hj : j < 24) :
    anti 30 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 12) (ht : t < 2 ^ 12)
    (h : prod gen 12 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 10 anticommuting pairs, so it needs 10 ebits. -/
theorem ebits (k : Nat) (hk : k < 10) (l : Nat) (hl : l < 10) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 9 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 24 → anti 30 e (gen i) = false) : 9 ≤ weight 20 e :=
  distance_of_check 20 10 12 8 9 4 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 9 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 9. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 9 ∧
    (∀ i, i < 24 → anti 30 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 12 → t < 2 ^ 12 → prod gen 12 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C20_6_9_10
