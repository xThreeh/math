import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[27,9,12;16]]. Qubits 0 to 26 go through the channel;
qubits 27 to 42 are the receiver's halves of 16 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000000000001323130321
  010000000000000001032220201
  001000000000000001022322113
  000100000000000001132210223
  000010000000000002220221332
  000001000000000001223331132
  000000100000000000121021233
  000000010000000003200032023
  000000001000000000012132022
  000000000100000000130233333
  000000000010000003212012312
  000000000001000003001123300
  000000000000100002123110010
  000000000000010003203011133
  000000000000001001111231203
  000000000000000102133122320
  000000000000000010332111321
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C27_9_12_16

def gens : List Pauli :=
  [(225837057, 56360960), (459014144, 103415809), (67764226, 158859264), (24641536, 359792642),
   (656539652, 351797248), (1157103616, 467271684), (3025010696, 255328256), (7771521024, 326500360),
   (327155728, 661520384), (258867200, 1693319184), (871497760, 2658926592), (1316749312, 4522377248),
   (10713563200, 659030016), (18107334656, 1641807936), (742523008, 11522146304), (10179969024, 31986024576),
   (52083294464, 32997638144), (104267251712, 21319123200), (176090251776, 28721020928), (548546281472, 23356244480),
   (26227639296, 39151075328), (8952086528, 75411227648), (56936761344, 222159831040), (261485625344, 407626582016),
   (761726767104, 459026333696), (46977908736, 787093524480), (1909378392064, 570795884544), (1046329294848, 1113499901952),
   (2688462766080, 1309786767360), (5949290971136, 1483269357568), (1870747435008, 3894257778688), (2126207647744, 6697915940864),
   (711856029696, 7662676475904), (581214928896, 4570095878144)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(53311, 48272), (63224, 74929), (21877, 103039), (85326, 111919),
   (121627, 16958), (113758, 52215), (124404, 36740), (24686, 118363),
   (103821, 107513), (66867, 26620)]
def czs : List Pauli :=
  [(48272, 27823), (74929, 119369), (103039, 116490), (111919, 63585),
   (16958, 104741), (52215, 96169), (36740, 92784), (118363, 110133),
   (107513, 13940), (26620, 90831)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 17 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(1511, 222), (222, 1337), (2193, 483), (483, 2418),
   (4968, 611), (611, 4363), (8719, 974), (974, 8641),
   (17056, 897), (897, 16673), (33207, 308), (308, 32899),
   (65648, 638), (638, 66062), (829, 962), (962, 255),
   (155, 758), (758, 621), (11, 91), (91, 80),
   (954, 12), (12, 950), (584, 417), (417, 1001),
   (428, 921), (921, 565), (868, 990), (990, 186),
   (546, 157), (157, 703), (56, 440), (440, 384),
   (454, 796), (796, 730)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(22973, 23062), (91366, 9167), (21952, 91497), (92613, 128585),
   (95875, 127841), (32147, 35174), (68490, 9167), (126120, 63899),
   (35871, 112826), (89408, 78300)]
def czs' : List Pauli :=
  [(23062, 939), (9167, 83753), (91497, 77993), (128585, 40844),
   (127841, 34274), (35174, 62709), (9167, 75845), (63899, 70963),
   (112826, 79013), (78300, 27804)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (1, 1), (4, 2), (2, 6),
   (15, 3), (12, 15), (87, 4), (4, 83),
   (352, 192), (416, 352), (776, 113), (889, 776),
   (6251, 2197), (13310, 6478), (20819, 10255), (10255, 31068)]
def vs : List (Nat × Nat) :=
  [(2, 0), (0, 2), (17, 1), (16, 17),
   (39, 1), (1, 38), (177, 2), (228, 181),
   (1104, 114), (114, 1058), (2460, 1182), (1942, 3443),
   (2197, 4350), (6478, 10928), (48228, 11007), (38555, 48228)]
/-- Products of generators whose channel parts form 16 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 17 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 17 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (16779154, 67153044)

theorem size : gens.length = 34 ∧ 27 + 16 - 34 = 9 := by decide +kernel
theorem small : allBelow 34 (fun i => decide ((gen i).1 < 2 ^ 43) &&
    decide ((gen i).2 < 2 ^ 43)) = true := by decide +kernel
theorem systematic : systematicB 17 gen = true := by decide +kernel
theorem columns : colsB 17 10 (fun i => tail 17 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 17
    (fun i => tail 10 (prod gen 17 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 17 10 (fun i => prod gen 17 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 43 34 gen = true := by decide +kernel
theorem ebits_check : pairsB 27 16 U V = true := by decide +kernel
theorem search : go 17 12 6 CX CZ 10 0 0 0 0 = true := by decide +kernel
theorem search' : go 17 12 6 CX' CZ' 10 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 43 34 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 17 (logical.1 % 2 ^ 17) (logical.2 % 2 ^ 17) ≠ logical) = true := by
  decide +kernel

/-- The 34 generators commute pairwise on the 43 qubits. -/
theorem commute (i : Nat) (hi : i < 34) (j : Nat) (hj : j < 34) :
    anti 43 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 17) (ht : t < 2 ^ 17)
    (h : prod gen 17 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 16 anticommuting pairs, so it needs 16 ebits. -/
theorem ebits (k : Nat) (hk : k < 16) (l : Nat) (hl : l < 16) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 12 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 34 → anti 43 e (gen i) = false) : 12 ≤ weight 27 e :=
  distance_of_check 27 16 17 10 12 6 6 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 12 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 12. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 12 ∧
    (∀ i, i < 34 → anti 43 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 17 → t < 2 ^ 17 → prod gen 17 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C27_9_12_16
