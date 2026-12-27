import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[24,6,12;14]]. Qubits 0 to 23 go through the channel;
qubits 24 to 37 are the receiver's halves of 14 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000000000003122201
  010000000000000012210213
  001000000000000002032211
  000100000000000030122121
  000010000000000012023210
  000001000000000030201122
  000000100000000021300122
  000000010000000012121032
  000000001000000020211032
  000000000100000023211201
  000000000010000011023122
  000000000001000021210023
  000000000000100021302211
  000000000000010021112320
  000000000000001002231112
  000000000000000112122300
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C24_6_12_14

def gens : List Pauli :=
  [(25559041, 3801088), (3801088, 29097985), (46727170, 10878976), (77987840, 7274498),
   (247988228, 3801088), (37355520, 150077444), (61145096, 89718784), (22609920, 50069512),
   (424738832, 171573248), (708444160, 124452880), (338755616, 549781504), (113573888, 284426272),
   (1411776576, 482672640), (3133472768, 987955264), (72679552, 2378825728), (197787648, 1268711552),
   (7488405760, 449118208), (16253255680, 916259072), (2744779264, 6965100544), (8240168960, 10682696192),
   (25538266112, 3671588864), (14207680512, 20382942208), (60339914752, 717553664), (5046075392, 51913885696),
   (134398480384, 54562979840), (200524759040, 1794314240), (39916019712, 138905976832), (15358558208, 107313307648),
   (123068760064, 193853259776), (196772495360, 77711425536), (68252172288, 104464384), (10472783872, 51608780800)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(49106, 15208), (64726, 49815), (60331, 23394), (44955, 50333),
   (62381, 46109), (22143, 45591), (31870, 11752), (22509, 19938)]
def czs : List Pauli :=
  [(15208, 33978), (49815, 15937), (23394, 45257), (50333, 27398),
   (46109, 18352), (45591, 58472), (11752, 20886), (19938, 6671)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 16 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(355, 101), (101, 262), (707, 41), (41, 746),
   (1182, 252), (252, 1122), (2132, 176), (176, 2276),
   (4181, 111), (111, 4154), (8245, 116), (116, 8257),
   (16567, 206), (206, 16505), (32925, 186), (186, 32807),
   (211, 231), (231, 52), (97, 237), (237, 140),
   (245, 50), (50, 199), (207, 50), (50, 253),
   (39, 56), (56, 31), (1, 93), (93, 92),
   (94, 237), (237, 179), (47, 237), (237, 194)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(23776, 58131), (54423, 3536), (16265, 58229), (14930, 62166),
   (31056, 15532), (18910, 57279), (44142, 58229), (52746, 50124)]
def czs' : List Pauli :=
  [(58131, 49139), (3536, 55623), (58229, 56572), (62166, 51332),
   (15532, 17916), (57279, 38497), (58229, 20251), (50124, 3526)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (0, 2), (6, 2),
   (20, 14), (14, 26), (95, 43), (43, 116),
   (308, 78), (378, 308), (1494, 162), (3229, 406),
   (6366, 2097), (2097, 4335)]
def vs : List (Nat × Nat) :=
  [(0, 1), (1, 8), (11, 1), (2, 4),
   (2, 34), (52, 12), (6, 143), (137, 6),
   (677, 70), (370, 685), (162, 1396), (406, 3339),
   (340, 11433), (11773, 340)]
/-- Products of generators whose channel parts form 14 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 16 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 16 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (12594067, 24586)

theorem size : gens.length = 32 ∧ 24 + 14 - 32 = 6 := by decide +kernel
theorem small : allBelow 32 (fun i => decide ((gen i).1 < 2 ^ 38) &&
    decide ((gen i).2 < 2 ^ 38)) = true := by decide +kernel
theorem systematic : systematicB 16 gen = true := by decide +kernel
theorem columns : colsB 16 8 (fun i => tail 16 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 16
    (fun i => tail 8 (prod gen 16 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 16 8 (fun i => prod gen 16 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 38 32 gen = true := by decide +kernel
theorem ebits_check : pairsB 24 14 U V = true := by decide +kernel
theorem search : go 16 12 6 CX CZ 8 0 0 0 0 = true := by decide +kernel
theorem search' : go 16 12 6 CX' CZ' 8 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 38 32 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 16 (logical.1 % 2 ^ 16) (logical.2 % 2 ^ 16) ≠ logical) = true := by
  decide +kernel

/-- The 32 generators commute pairwise on the 38 qubits. -/
theorem commute (i : Nat) (hi : i < 32) (j : Nat) (hj : j < 32) :
    anti 38 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 16) (ht : t < 2 ^ 16)
    (h : prod gen 16 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 14 anticommuting pairs, so it needs 14 ebits. -/
theorem ebits (k : Nat) (hk : k < 14) (l : Nat) (hl : l < 14) :
    anti 24 (U k) (V l) = decide (k = l) ∧ anti 24 (U k) (U l) = false ∧
    anti 24 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 12 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 24) (h2 : e.2 < 2 ^ 24) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 32 → anti 38 e (gen i) = false) : 12 ≤ weight 24 e :=
  distance_of_check 24 14 16 8 12 6 6 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 12 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 12. -/
theorem distance_attained : logical.1 < 2 ^ 24 ∧ logical.2 < 2 ^ 24 ∧ weight 24 logical = 12 ∧
    (∀ i, i < 32 → anti 38 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 16 → t < 2 ^ 16 → prod gen 16 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C24_6_12_14
