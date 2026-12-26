import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[27,8,12;15]]. Qubits 0 to 26 go through the channel;
qubits 27 to 41 are the receiver's halves of 15 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000000000000032113211
  010000000000000001310333101
  001000000000000000213003112
  000100000000000000001103232
  000010000000000002123300032
  000001000000000002132120032
  000000100000000001100101123
  000000010000000002233103002
  000000001000000001333321003
  000000000100000000001011212
  000000000010000000233112023
  000000000001000000332001121
  000000000000100002221322222
  000000000000010002303322232
  000000000000001001011131021
  000000000000000101013020133
  000000000000000012201323230
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C27_8_12_15

def gens : List Pauli :=
  [(250085377, 26738688), (26738688, 258998273), (502136834, 14942208), (551813120, 218759170),
   (462946308, 613679104), (76808192, 520880132), (1253048328, 260046848), (2407530496, 87031816),
   (2050228240, 2654601216), (238682112, 1947074576), (5673582624, 509214720), (11783503872, 1014366240),
   (2644901952, 11911823360), (637534208, 6637879360), (33432273024, 345899008), (57254215680, 1009123456),
   (2629697792, 28932046848), (18731499520, 40278032640), (115474432512, 23035117568), (151078830080, 51536462336),
   (501915059200, 61851041792), (618586177536, 25147212800), (1536617613312, 9027977216), (3016578826240, 5361371136),
   (28054654976, 102809600000), (116768243712, 251656015872), (897148264448, 2221973831680), (430167162880, 1150879408128),
   (267445223424, 797156835328), (150764257280, 478867505152), (3976587804672, 466109857792), (1953779154944, 911762685952),
   (387263299584, 2279082426368), (788460339200, 1311463899136)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(127474, 78000), (70900, 81286), (53270, 7601), (88617, 44469),
   (17641, 78098), (112417, 127266), (32576, 78991), (113231, 78345),
   (24133, 130168), (31423, 47100)]
def czs : List Pauli :=
  [(78000, 49474), (81286, 10610), (7601, 52647), (44469, 128924),
   (78098, 95739), (127266, 17923), (78991, 84943), (78345, 34886),
   (130168, 107069), (47100, 52547)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 17 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(1582, 41), (41, 1543), (2929, 997), (997, 2196),
   (5021, 653), (653, 4368), (8408, 532), (532, 8908),
   (17125, 844), (844, 16809), (33254, 568), (568, 33758),
   (65863, 21), (21, 65874), (995, 219), (219, 824),
   (53, 822), (822, 771), (856, 232), (232, 944),
   (102, 382), (382, 280), (134, 965), (965, 835),
   (542, 203), (203, 725), (376, 407), (407, 239),
   (727, 586), (586, 157), (742, 263), (263, 993),
   (20, 428), (428, 440)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(63761, 47303), (10593, 62848), (28715, 109918), (91320, 87733),
   (87782, 9704), (107152, 67363), (47208, 24210), (127546, 80518),
   (102388, 109842), (39849, 18750)]
def czs' : List Pauli :=
  [(47303, 16854), (62848, 56545), (109918, 122229), (87733, 12813),
   (9704, 94990), (67363, 42419), (24210, 59130), (80518, 51388),
   (109842, 8934), (18750, 53911)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0), (0, 3), (9, 1),
   (1, 8), (42, 5), (5, 47), (166, 38),
   (128, 166), (976, 199), (199, 791), (1555, 662),
   (662, 1157), (3599, 436), (436, 4027)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 5), (6, 0), (7, 21),
   (27, 6), (27, 68), (95, 27), (321, 17),
   (183, 374), (4540, 93), (4657, 4475), (4968, 21359),
   (16391, 4968), (1691, 8347), (9728, 1691)]
/-- Products of generators whose channel parts form 15 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 17 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 17 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (16890447, 78345)

theorem size : gens.length = 34 ∧ 27 + 15 - 34 = 8 := by decide +kernel
theorem small : allBelow 34 (fun i => decide ((gen i).1 < 2 ^ 42) &&
    decide ((gen i).2 < 2 ^ 42)) = true := by decide +kernel
theorem systematic : systematicB 17 gen = true := by decide +kernel
theorem columns : colsB 17 10 (fun i => tail 17 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 17
    (fun i => tail 10 (prod gen 17 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 17 10 (fun i => prod gen 17 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 42 34 gen = true := by decide +kernel
theorem ebits_check : pairsB 27 15 U V = true := by decide +kernel
theorem search : go 17 12 6 CX CZ 10 0 0 0 0 = true := by decide +kernel
theorem search' : go 17 12 6 CX' CZ' 10 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 42 34 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 17 (logical.1 % 2 ^ 17) (logical.2 % 2 ^ 17) ≠ logical) = true := by
  decide +kernel

/-- The 34 generators commute pairwise on the 42 qubits. -/
theorem commute (i : Nat) (hi : i < 34) (j : Nat) (hj : j < 34) :
    anti 42 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 17) (ht : t < 2 ^ 17)
    (h : prod gen 17 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 15 anticommuting pairs, so it needs 15 ebits. -/
theorem ebits (k : Nat) (hk : k < 15) (l : Nat) (hl : l < 15) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 12 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 34 → anti 42 e (gen i) = false) : 12 ≤ weight 27 e :=
  distance_of_check 27 15 17 10 12 6 6 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 12 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 12. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 12 ∧
    (∀ i, i < 34 → anti 42 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 17 → t < 2 ^ 17 → prod gen 17 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C27_8_12_15
