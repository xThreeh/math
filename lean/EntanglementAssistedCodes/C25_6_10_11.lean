import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[25,6,10;11]]. Qubits 0 to 24 go through the channel;
qubits 25 to 35 are the receiver's halves of 11 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000000000000003102301303
  0100000000000003003233011
  0010000000000002121202310
  0001000000000002033113003
  0000100000000003303010113
  0000010000000003110033103
  0000001000000002202012131
  0000000100000000133303110
  0000000010000003113310030
  0000000001000001313302003
  0000000000100001132210022
  0000000000010000012132212
  0000000000001003001303132
  0000000000000100010313313
  0000000000000012310221102
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C25_6_10_11

def gens : List Pauli :=
  [(57245697, 21790720), (88899584, 2424833), (28606466, 71073792), (3964928, 59244546),
   (214237188, 74088448), (510296064, 45056004), (54394888, 220626944), (86409216, 303595528),
   (567640080, 252018688), (1090879488, 349175824), (359890976, 959479808), (791707648, 1749221408),
   (4291821632, 178618368), (849707008, 2541060160), (4545511552, 506331136), (439222272, 4508942464),
   (9103704320, 7223410688), (24470388736, 8389853440), (14278427136, 19682623488), (3979149312, 15470854656),
   (46507721728, 23010869248), (5092802560, 50190976000), (16552429568, 3446931456), (20224147456, 5166204928),
   (63131389952, 50560794624), (41031335936, 30656434176), (24024588288, 9452388352), (17908105216, 34335760384),
   (43526602752, 2669248512), (20486651904, 36733370368)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(17996, 20863), (1509, 16976), (27428, 1164), (7237, 4059),
   (19470, 30599), (25944, 18466), (19013, 15086), (22768, 10245),
   (11414, 5440), (23618, 32313)]
def czs : List Pauli :=
  [(20863, 5939), (16976, 18357), (1164, 28584), (4059, 5022),
   (30599, 15241), (18466, 11642), (15086, 28843), (10245, 28917),
   (5440, 14806), (32313, 8827)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 15 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(1098, 1014), (1014, 1980), (2543, 20), (20, 2555),
   (4483, 883), (883, 4848), (8719, 734), (734, 8401),
   (16685, 455), (455, 16618), (1000, 419), (419, 587),
   (71, 318), (318, 377), (704, 509), (509, 829),
   (393, 24), (24, 401), (652, 991), (991, 339),
   (821, 925), (925, 168), (45, 604), (604, 625),
   (762, 350), (350, 932), (947, 392), (392, 571),
   (365, 418), (418, 207)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(27626, 1716), (25138, 21117), (20609, 7899), (25843, 16328),
   (11215, 8143), (15575, 16613), (19070, 6813), (21791, 26297),
   (5059, 30453), (14501, 3597)]
def czs' : List Pauli :=
  [(1716, 27998), (21117, 12367), (7899, 20058), (16328, 23355),
   (8143, 13312), (16613, 31794), (6813, 20707), (26297, 13222),
   (30453, 25910), (3597, 13992)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (6, 1), (7, 6),
   (25, 2), (2, 27), (80, 29), (142, 9),
   (305, 194), (194, 499), (1787, 243)]
def vs : List (Nat × Nat) :=
  [(0, 2), (2, 0), (11, 0), (0, 11),
   (44, 12), (57, 46), (29, 77), (9, 135),
   (82, 711), (932, 144), (243, 1544)]
/-- Products of generators whose channel parts form 11 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 15 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 15 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (18890242, 4207650)

theorem size : gens.length = 30 ∧ 25 + 11 - 30 = 6 := by decide +kernel
theorem small : allBelow 30 (fun i => decide ((gen i).1 < 2 ^ 36) &&
    decide ((gen i).2 < 2 ^ 36)) = true := by decide +kernel
theorem systematic : systematicB 15 gen = true := by decide +kernel
theorem columns : colsB 15 10 (fun i => tail 15 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 15
    (fun i => tail 10 (prod gen 15 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 15 10 (fun i => prod gen 15 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 36 30 gen = true := by decide +kernel
theorem ebits_check : pairsB 25 11 U V = true := by decide +kernel
theorem search : go 15 10 5 CX CZ 10 0 0 0 0 = true := by decide +kernel
theorem search' : go 15 10 5 CX' CZ' 10 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 36 30 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 15 (logical.1 % 2 ^ 15) (logical.2 % 2 ^ 15) ≠ logical) = true := by
  decide +kernel

/-- The 30 generators commute pairwise on the 36 qubits. -/
theorem commute (i : Nat) (hi : i < 30) (j : Nat) (hj : j < 30) :
    anti 36 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 15) (ht : t < 2 ^ 15)
    (h : prod gen 15 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 11 anticommuting pairs, so it needs 11 ebits. -/
theorem ebits (k : Nat) (hk : k < 11) (l : Nat) (hl : l < 11) :
    anti 25 (U k) (V l) = decide (k = l) ∧ anti 25 (U k) (U l) = false ∧
    anti 25 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 10 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 25) (h2 : e.2 < 2 ^ 25) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 30 → anti 36 e (gen i) = false) : 10 ≤ weight 25 e :=
  distance_of_check 25 11 15 10 10 5 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 10 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 10. -/
theorem distance_attained : logical.1 < 2 ^ 25 ∧ logical.2 < 2 ^ 25 ∧ weight 25 logical = 10 ∧
    (∀ i, i < 30 → anti 36 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 15 → t < 2 ^ 15 → prod gen 15 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C25_6_10_11
