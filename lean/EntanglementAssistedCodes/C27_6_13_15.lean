import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[27,6,13;15]]. Qubits 0 to 26 go through the channel;
qubits 27 to 41 are the receiver's halves of 15 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000000000000231003020
  010000000000000000022313022
  001000000000000000010322003
  000100000000000000200233010
  000010000000000000320302100
  000001000000000000210022332
  000000100000000000103230002
  000000010000000000002021303
  000000001000000000201032223
  000000000100000000300123222
  000000000010000000320000231
  000000000001000000003100232
  000000000000100000032010320
  000000000000010000332221200
  000000000000001000223220310
  000000000000000100132202032
  000000000000000010023202123
  000000000000000001222330201
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C27_6_13_15

def gens : List Pauli :=
  [(144179201, 42729472), (311164928, 34865153), (14680066, 381157376), (112721920, 240648194),
   (740818948, 350224384), (1423966208, 147324932), (314572808, 954466304), (954466304, 1914961928),
   (4179886096, 1756102656), (1219231744, 3649568784), (5553782816, 3485728768), (11673010176, 3167485984),
   (21346123840, 1148190720), (1819279360, 19933691968), (494928000, 6531579904), (6665797632, 15046017152),
   (53759443200, 19591856128), (88177115136, 462684416), (42557768192, 82942623744), (6304301056, 46160413184),
   (274441962496, 4211867648), (454243909632, 18606457856), (1098340370432, 90044366848), (1501880647680, 35653683200),
   (1621774307328, 127961399296), (2026336944128, 99762573312), (466013134848, 652188844032), (308188807168, 1693054935040),
   (58167672832, 149946105856), (72770912256, 297869787136), (4254199480320, 757906014208), (804882219008, 4178142593024),
   (876258328576, 4236695306240), (3480646844416, 3802583859200), (1506667528192, 1441523302400), (1807400828928, 1075438288896)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(180585, 157497), (214070, 259091), (176515, 260290), (125512, 254046),
   (29350, 156652), (106932, 99135), (208656, 163744), (86795, 106275),
   (167522, 101350)]
def czs : List Pauli :=
  [(157497, 42576), (259091, 45093), (260290, 84289), (254046, 133654),
   (156652, 135498), (99135, 8843), (163744, 86192), (106275, 52264),
   (101350, 198020)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 18 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(792, 39), (39, 831), (1106, 153), (153, 1227),
   (2473, 373), (373, 2268), (4484, 189), (189, 4409),
   (8663, 27), (27, 8652), (16803, 132), (132, 16679),
   (32837, 411), (411, 33246), (65877, 178), (178, 66023),
   (131580, 192), (192, 131388), (21, 349), (349, 328),
   (2, 371), (371, 369), (49, 399), (399, 446),
   (381, 311), (311, 74), (37, 116), (116, 81),
   (234, 315), (315, 465), (346, 456), (456, 146),
   (482, 461), (461, 47), (398, 141), (141, 259)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(222379, 220767), (235747, 23761), (68085, 211501), (72543, 248410),
   (60749, 30430), (69033, 29837), (30422, 108292), (51414, 231914),
   (151545, 122436)]
def czs' : List Pauli :=
  [(220767, 15092), (23761, 246834), (211501, 144344), (248410, 184581),
   (30430, 39827), (29837, 96548), (108292, 119250), (231914, 213308),
   (122436, 233917)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (7, 0), (0, 7),
   (18, 13), (34, 16), (16, 50), (90, 1),
   (324, 74), (74, 270), (1400, 377), (1025, 1400),
   (2881, 1533), (1533, 3772), (59954, 2845)]
def vs : List (Nat × Nat) :=
  [(0, 2), (2, 0), (10, 3), (14, 10),
   (13, 31), (140, 30), (176, 156), (1, 91),
   (144, 660), (832, 218), (16790, 222), (222, 16712),
   (8969, 1107), (10074, 8969), (2845, 57647)]
/-- Products of generators whose channel parts form 15 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 18 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 18 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (67276386, 101350)

theorem size : gens.length = 36 ∧ 27 + 15 - 36 = 6 := by decide +kernel
theorem small : allBelow 36 (fun i => decide ((gen i).1 < 2 ^ 42) &&
    decide ((gen i).2 < 2 ^ 42)) = true := by decide +kernel
theorem systematic : systematicB 18 gen = true := by decide +kernel
theorem columns : colsB 18 9 (fun i => tail 18 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 18
    (fun i => tail 9 (prod gen 18 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 18 9 (fun i => prod gen 18 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 42 36 gen = true := by decide +kernel
theorem ebits_check : pairsB 27 15 U V = true := by decide +kernel
theorem search : go 18 13 6 CX CZ 9 0 0 0 0 = true := by decide +kernel
theorem search' : go 18 13 7 CX' CZ' 9 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 42 36 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 18 (logical.1 % 2 ^ 18) (logical.2 % 2 ^ 18) ≠ logical) = true := by
  decide +kernel

/-- The 36 generators commute pairwise on the 42 qubits. -/
theorem commute (i : Nat) (hi : i < 36) (j : Nat) (hj : j < 36) :
    anti 42 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 18) (ht : t < 2 ^ 18)
    (h : prod gen 18 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 15 anticommuting pairs, so it needs 15 ebits. -/
theorem ebits (k : Nat) (hk : k < 15) (l : Nat) (hl : l < 15) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 13 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 36 → anti 42 e (gen i) = false) : 13 ≤ weight 27 e :=
  distance_of_check 27 15 18 9 13 6 7 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 13 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 13. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 13 ∧
    (∀ i, i < 36 → anti 42 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 18 → t < 2 ^ 18 → prod gen 18 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C27_6_13_15
