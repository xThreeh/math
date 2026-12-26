import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[25,6,9;9]]. Qubits 0 to 24 go through the channel;
qubits 25 to 33 are the receiver's halves of 9 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000000000021302300330
  0100000000000012322223320
  0010000000000023220102330
  0001000000000030010222120
  0000100000000022300212011
  0000010000000000111202311
  0000001000000032123300020
  0000000100000011112231121
  0000000010000000102331120
  0000000001000021101231012
  0000000000100032311120032
  0000000000010011320330032
  0000000000001031302110121
  0000000000000122101132112
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C25_6_9_9

def gens : List Pauli :=
  [(46759937, 13451264), (114114560, 311297), (207699970, 16744448), (50298880, 144621570),
   (13139972, 48480256), (48480256, 69943300), (373440520, 12075008), (616054784, 16384008),
   (428933136, 573161472), (36290560, 498647056), (1103560736, 342360064), (342360064, 2007957536),
   (1510817856, 1854849024), (1217314816, 310607936), (3379806336, 580648960), (7023099904, 1575993472),
   (1048117504, 3936092160), (2124152832, 5719261440), (12729025024, 6595035136), (6930579456, 11973542400),
   (11149460480, 12709904384), (16468000768, 6159238144), (12022564864, 6502940672), (6469386240, 12029446144),
   (15222820864, 16785948672), (14739128320, 3520892928), (13100720128, 11294261248), (11327815680, 4729987072)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(10903, 13917), (16083, 9302), (9188, 7191), (3310, 2118),
   (14243, 4547), (14014, 3067), (5146, 12170), (9148, 8254),
   (12680, 39), (13306, 7631), (16048, 11776)]
def czs : List Pauli :=
  [(13917, 7370), (9302, 6789), (7191, 16371), (2118, 1192),
   (4547, 9824), (3067, 15685), (12170, 15248), (8254, 898),
   (39, 12719), (7631, 11829), (11776, 4272)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 14 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(2289, 1289), (1289, 3576), (4354, 1021), (1021, 4863),
   (9219, 486), (486, 9701), (914, 246), (246, 868),
   (946, 1506), (1506, 1616), (344, 1127), (1127, 1343),
   (852, 1186), (1186, 2038), (147, 1804), (1804, 1951),
   (655, 672), (672, 47), (1938, 424), (424, 1594),
   (1984, 1457), (1457, 625), (525, 1819), (1819, 1302),
   (195, 1164), (1164, 1103), (123, 790), (790, 877)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(13734, 3107), (7138, 10364), (14830, 12462), (13219, 6787),
   (3827, 11274), (10095, 1918), (13407, 62), (199, 5982),
   (10477, 11927), (9946, 10626), (6901, 7409)]
def czs' : List Pauli :=
  [(3107, 14725), (10364, 13214), (12462, 2368), (6787, 10528),
   (11274, 8953), (1918, 8209), (62, 13409), (5982, 6041),
   (11927, 1658), (10626, 3928), (7409, 1540)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (1, 1), (3, 1), (8, 1),
   (1, 9), (32, 18), (184, 19), (171, 184),
   (938, 264)]
def vs : List (Nat × Nat) :=
  [(4, 0), (1, 4), (1, 2), (1, 22),
   (31, 0), (18, 50), (258, 56), (56, 314),
   (264, 674)]
/-- Products of generators whose channel parts form 9 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 14 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 14 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (16793264, 11776)

theorem size : gens.length = 28 ∧ 25 + 9 - 28 = 6 := by decide +kernel
theorem small : allBelow 28 (fun i => decide ((gen i).1 < 2 ^ 34) &&
    decide ((gen i).2 < 2 ^ 34)) = true := by decide +kernel
theorem systematic : systematicB 14 gen = true := by decide +kernel
theorem columns : colsB 14 11 (fun i => tail 14 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 14
    (fun i => tail 11 (prod gen 14 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 14 11 (fun i => prod gen 14 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 34 28 gen = true := by decide +kernel
theorem ebits_check : pairsB 25 9 U V = true := by decide +kernel
theorem search : go 14 9 4 CX CZ 11 0 0 0 0 = true := by decide +kernel
theorem search' : go 14 9 5 CX' CZ' 11 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 34 28 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 14 (logical.1 % 2 ^ 14) (logical.2 % 2 ^ 14) ≠ logical) = true := by
  decide +kernel

/-- The 28 generators commute pairwise on the 34 qubits. -/
theorem commute (i : Nat) (hi : i < 28) (j : Nat) (hj : j < 28) :
    anti 34 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 14) (ht : t < 2 ^ 14)
    (h : prod gen 14 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 9 anticommuting pairs, so it needs 9 ebits. -/
theorem ebits (k : Nat) (hk : k < 9) (l : Nat) (hl : l < 9) :
    anti 25 (U k) (V l) = decide (k = l) ∧ anti 25 (U k) (U l) = false ∧
    anti 25 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 9 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 25) (h2 : e.2 < 2 ^ 25) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 28 → anti 34 e (gen i) = false) : 9 ≤ weight 25 e :=
  distance_of_check 25 9 14 11 9 4 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 9 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 9. -/
theorem distance_attained : logical.1 < 2 ^ 25 ∧ logical.2 < 2 ^ 25 ∧ weight 25 logical = 9 ∧
    (∀ i, i < 28 → anti 34 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 14 → t < 2 ^ 14 → prod gen 14 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C25_6_9_9
