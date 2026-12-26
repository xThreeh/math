import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[21,6,11;13]]. Qubits 0 to 20 go through the channel;
qubits 21 to 33 are the receiver's halves of 13 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000000001112203
  010000000000003231030
  001000000000003023031
  000100000000002003133
  000010000000000103323
  000001000000002102131
  000000100000003330210
  000000010000001210312
  000000001000001321210
  000000000100003021121
  000000000010001330302
  000000000001002231011
  000000000000100312303
  000000000000010113122
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C21_6_11_13

def gens : List Pauli :=
  [(3260417, 1441792), (1441792, 2605057), (7028738, 638976), (638976, 6455298),
   (16400388, 737280), (17514496, 7405572), (6160392, 24788992), (8011776, 10764296),
   (47611920, 14548992), (90046464, 25722896), (20742176, 61489152), (61489152, 118931488),
   (201965632, 90554368), (308658176, 49020992), (263012480, 380928000), (78938112, 228180096),
   (797622528, 535134208), (1290108928, 359612672), (402014720, 946421760), (48840704, 1881080320),
   (2563097600, 395673600), (6963953664, 223364096), (110823424, 3831611392), (2271330304, 5410310144),
   (11862904832, 7639302144), (1675001856, 11354181632), (810000384, 3606708224), (3464101888, 5062369280)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(3497, 2670), (10419, 7618), (13189, 3910), (6947, 12349),
   (9065, 5585), (11216, 8766), (11940, 13465)]
def czs : List Pauli :=
  [(2670, 1991), (7618, 13681), (3910, 15555), (12349, 11038),
   (5585, 14008), (8766, 2542), (13465, 6717)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 14 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(209, 105), (105, 184), (302, 86), (86, 376),
   (552, 76), (76, 612), (1104, 63), (63, 1135),
   (2067, 37), (37, 2102), (4110, 63), (63, 4145),
   (8240, 26), (26, 8234), (93, 23), (23, 74),
   (87, 52), (52, 99), (116, 69), (69, 49),
   (13, 89), (89, 84), (102, 75), (75, 45),
   (19, 83), (83, 64), (31, 114), (114, 109)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(11048, 7865), (472, 14570), (11292, 958), (10443, 3181),
   (1587, 13802), (11135, 8505), (13710, 15879)]
def czs' : List Pauli :=
  [(7865, 13713), (14570, 14642), (958, 12194), (3181, 9382),
   (13802, 13273), (8505, 2630), (15879, 2953)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0), (6, 0), (0, 6),
   (23, 10), (10, 29), (114, 63), (63, 77),
   (445, 181), (181, 264), (1195, 95), (1268, 1195),
   (6223, 2817)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 3), (2, 9), (11, 2),
   (40, 12), (51, 34), (55, 180), (241, 8),
   (736, 226), (514, 736), (2250, 565), (1694, 2720),
   (2817, 4942)]
/-- Products of generators whose channel parts form 13 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 14 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 14 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (1314253, 8520)

theorem size : gens.length = 28 ∧ 21 + 13 - 28 = 6 := by decide +kernel
theorem small : allBelow 28 (fun i => decide ((gen i).1 < 2 ^ 34) &&
    decide ((gen i).2 < 2 ^ 34)) = true := by decide +kernel
theorem systematic : systematicB 14 gen = true := by decide +kernel
theorem columns : colsB 14 7 (fun i => tail 14 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 14
    (fun i => tail 7 (prod gen 14 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 14 7 (fun i => prod gen 14 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 34 28 gen = true := by decide +kernel
theorem ebits_check : pairsB 21 13 U V = true := by decide +kernel
theorem search : go 14 11 5 CX CZ 7 0 0 0 0 = true := by decide +kernel
theorem search' : go 14 11 6 CX' CZ' 7 0 0 0 0 = true := by decide +kernel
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

/-- On the channel qubits the group contains 13 anticommuting pairs, so it needs 13 ebits. -/
theorem ebits (k : Nat) (hk : k < 13) (l : Nat) (hl : l < 13) :
    anti 21 (U k) (V l) = decide (k = l) ∧ anti 21 (U k) (U l) = false ∧
    anti 21 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 11 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 21) (h2 : e.2 < 2 ^ 21) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 28 → anti 34 e (gen i) = false) : 11 ≤ weight 21 e :=
  distance_of_check 21 13 14 7 11 5 6 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 11 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 11. -/
theorem distance_attained : logical.1 < 2 ^ 21 ∧ logical.2 < 2 ^ 21 ∧ weight 21 logical = 11 ∧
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

end EaCodes.C21_6_11_13
