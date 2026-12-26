import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[30,8,14;18]]. Qubits 0 to 29 go through the channel;
qubits 30 to 47 are the receiver's halves of 18 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000000000000000103310320
  010000000000000000000011012121
  001000000000000000000333113023
  000100000000000000001111101111
  000010000000000000001310113212
  000001000000000000002112313311
  000000100000000000001330013320
  000000010000000000002312010103
  000000001000000000001121212201
  000000000100000000002001210222
  000000000010000000003032310323
  000000000001000000000300311313
  000000000000100000003023313010
  000000000000010000003330310012
  000000000000001000003130112103
  000000000000000100001132313122
  000000000000000010000321310101
  000000000000000001002323012221
  000000000000000000100033010113
  000000000000000000010133111301
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C30_8_14_18

def gens : List Pauli :=
  [(1268776961, 427819008), (427819008, 1377828865), (2864709634, 335544320), (4630511616, 1052770306),
   (2816475140, 5182062592), (887095296, 2466250756), (9629073416, 0), (25769803776, 1039138824),
   (56227790864, 5035261952), (80197189632, 3142582288), (3210739744, 13112442880), (227540992, 20181942304),
   (195663233088, 12287213568), (78859206656, 162438053952), (10374611072, 35981885440), (61751689216, 103260618880),
   (329146958080, 35655778304), (117260156928, 379835121920), (590599946752, 255434162176), (180272234496, 777314632192),
   (2063384708096, 667763605504), (2858196926464, 500674069504), (438071986176, 2410166616064), (221880778752, 1412339599360),
   (4505816010752, 1835122294784), (690513510400, 8507562659840), (16862367719424, 5169554128896), (6243295952896, 9814839140352),
   (33847218552832, 10965660729344), (48276041629696, 7905141080064), (33993851437056, 12954523140096), (48237679476736, 6839646322688),
   (22219671535616, 46981596577792), (9497269501952, 32528652107776), (107075189473280, 67979080368128), (227425446264832, 52422195150848),
   (29514927439872, 83984339959808), (52212319387648, 145841419714560), (111665658462208, 104119817732096), (262395805040640, 203600360374272)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(164856, 161440), (573737, 207060), (201146, 1045828), (100266, 955557),
   (541468, 114465), (1048567, 0), (674058, 184694), (508826, 659313),
   (441983, 165447), (762682, 323220)]
def czs : List Pauli :=
  [(161440, 62808), (207060, 780797), (1045828, 845054), (955557, 987919),
   (114465, 654397), (0, 1048567), (184694, 563324), (659313, 904427),
   (165447, 276536), (323220, 1002926)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 20 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(1376, 314), (314, 1114), (2851, 147), (147, 2992),
   (4995, 711), (711, 4420), (8628, 132), (132, 8496),
   (16545, 542), (542, 17087), (33041, 102), (102, 33143),
   (66546, 679), (679, 65877), (131999, 210), (210, 131917),
   (262924, 898), (898, 262286), (524886, 654), (654, 524504),
   (549, 197), (197, 736), (498, 1013), (1013, 519),
   (908, 889), (889, 245), (589, 983), (983, 410),
   (333, 1007), (1007, 674), (772, 747), (747, 495),
   (590, 18), (18, 604), (470, 939), (939, 637),
   (122, 946), (946, 968), (177, 122), (122, 203)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(694512, 195654), (583985, 1041399), (236020, 28284), (1024913, 709137),
   (209531, 866451), (185402, 972897), (1021669, 588964), (849682, 454606),
   (303342, 424193), (478354, 457556)]
def czs' : List Pauli :=
  [(195654, 550070), (1041399, 461510), (28284, 259976), (709137, 356736),
   (866451, 920296), (972897, 789595), (588964, 485953), (454606, 661724),
   (424193, 186863), (457556, 112582)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (0, 2), (8, 0),
   (8, 8), (30, 10), (10, 20), (112, 5),
   (413, 2), (548, 254), (1803, 672), (672, 1451),
   (4287, 2875), (16375, 5506), (31700, 15275), (15275, 16511),
   (227297, 85557), (145876, 227297)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 4), (6, 0), (36, 0),
   (0, 36), (137, 1), (150, 131), (5, 117),
   (2, 415), (254, 730), (251, 2440), (2419, 251),
   (2875, 7044), (5506, 10869), (9094, 77691), (96041, 6189),
   (285609, 7035), (7035, 278738)]
/-- Products of generators whose channel parts form 18 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 20 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 20 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (671899808, 975333)

theorem size : gens.length = 40 ∧ 30 + 18 - 40 = 8 := by decide +kernel
theorem small : allBelow 40 (fun i => decide ((gen i).1 < 2 ^ 48) &&
    decide ((gen i).2 < 2 ^ 48)) = true := by decide +kernel
theorem systematic : systematicB 20 gen = true := by decide +kernel
theorem columns : colsB 20 10 (fun i => tail 20 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 20
    (fun i => tail 10 (prod gen 20 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 20 10 (fun i => prod gen 20 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 48 40 gen = true := by decide +kernel
theorem ebits_check : pairsB 30 18 U V = true := by decide +kernel
theorem search : go 20 14 7 CX CZ 10 0 0 0 0 = true := by decide +kernel
theorem search' : go 20 14 7 CX' CZ' 10 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 48 40 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 20 (logical.1 % 2 ^ 20) (logical.2 % 2 ^ 20) ≠ logical) = true := by
  decide +kernel

/-- The 40 generators commute pairwise on the 48 qubits. -/
theorem commute (i : Nat) (hi : i < 40) (j : Nat) (hj : j < 40) :
    anti 48 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 20) (ht : t < 2 ^ 20)
    (h : prod gen 20 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 18 anticommuting pairs, so it needs 18 ebits. -/
theorem ebits (k : Nat) (hk : k < 18) (l : Nat) (hl : l < 18) :
    anti 30 (U k) (V l) = decide (k = l) ∧ anti 30 (U k) (U l) = false ∧
    anti 30 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 14 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 30) (h2 : e.2 < 2 ^ 30) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 40 → anti 48 e (gen i) = false) : 14 ≤ weight 30 e :=
  distance_of_check 30 18 20 10 14 7 7 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 14 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 14. -/
theorem distance_attained : logical.1 < 2 ^ 30 ∧ logical.2 < 2 ^ 30 ∧ weight 30 logical = 14 ∧
    (∀ i, i < 40 → anti 48 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 20 → t < 2 ^ 20 → prod gen 20 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C30_8_14_18
