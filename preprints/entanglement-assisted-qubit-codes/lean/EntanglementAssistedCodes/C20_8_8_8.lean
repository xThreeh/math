import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[20,8,8;8]]. Qubits 0 to 19 go through the channel;
qubits 20 to 27 are the receiver's halves of 8 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  10000000002303002322
  01000000002210120102
  00100000001221010202
  00010000000111332010
  00001000000201211322
  00000100001211231103
  00000010001133301220
  00000001002032230210
  00000000102012012023
  00000000013001222013
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C20_8_8_8

def gens : List Pauli :=
  [(1189889, 994304), (3091456, 852993), (151554, 2657280), (560128, 1760258),
   (4236292, 661504), (9050112, 703492), (3471368, 5357568), (5357568, 16070664),
   (31694864, 8275968), (37636096, 15591440), (9155616, 36227072), (13158400, 18054176),
   (73497664, 6713344), (150368256, 14093376), (25464960, 135459840), (46330880, 70673536),
   (26775808, 34415616), (49095680, 17151232), (100410880, 139052032), (169460736, 80077312)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(487, 899), (126, 55), (302, 196), (956, 449),
   (690, 760), (790, 682), (889, 777), (230, 213),
   (985, 337), (23, 823)]
def czs : List Pauli :=
  [(899, 612), (55, 73), (196, 490), (449, 637),
   (760, 74), (682, 444), (777, 112), (213, 51),
   (337, 648), (823, 800)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 10 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(67, 977), (977, 914), (227, 150), (150, 117),
   (673, 719), (719, 110), (300, 708), (708, 1000),
   (268, 825), (825, 565), (851, 123), (123, 808),
   (674, 815), (815, 397), (76, 190), (190, 242),
   (340, 847), (847, 539), (344, 223), (223, 391)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(850, 885), (901, 998), (598, 974), (364, 1012),
   (403, 691), (190, 240), (142, 813), (713, 655),
   (617, 337), (313, 349)]
def czs' : List Pauli :=
  [(885, 39), (998, 99), (974, 408), (1012, 664),
   (691, 800), (240, 78), (813, 931), (655, 70),
   (337, 824), (349, 100)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (4, 0), (0, 4),
   (31, 4), (4, 27), (79, 2), (2, 77)]
def vs : List (Nat × Nat) :=
  [(0, 2), (2, 0), (9, 3), (14, 9),
   (4, 38), (34, 4), (2, 157), (159, 2)]
/-- Products of generators whose channel parts form 8 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 10 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 10 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (524311, 823)

theorem size : gens.length = 20 ∧ 20 + 8 - 20 = 8 := by decide +kernel
theorem small : allBelow 20 (fun i => decide ((gen i).1 < 2 ^ 28) &&
    decide ((gen i).2 < 2 ^ 28)) = true := by decide +kernel
theorem systematic : systematicB 10 gen = true := by decide +kernel
theorem columns : colsB 10 10 (fun i => tail 10 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 10
    (fun i => tail 10 (prod gen 10 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 10 10 (fun i => prod gen 10 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 28 20 gen = true := by decide +kernel
theorem ebits_check : pairsB 20 8 U V = true := by decide +kernel
theorem search : go 10 8 4 CX CZ 10 0 0 0 0 = true := by decide +kernel
theorem search' : go 10 8 4 CX' CZ' 10 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 28 20 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 10 (logical.1 % 2 ^ 10) (logical.2 % 2 ^ 10) ≠ logical) = true := by
  decide +kernel

/-- The 20 generators commute pairwise on the 28 qubits. -/
theorem commute (i : Nat) (hi : i < 20) (j : Nat) (hj : j < 20) :
    anti 28 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 10) (ht : t < 2 ^ 10)
    (h : prod gen 10 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 8 anticommuting pairs, so it needs 8 ebits. -/
theorem ebits (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 8) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 8 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 20 → anti 28 e (gen i) = false) : 8 ≤ weight 20 e :=
  distance_of_check 20 8 10 10 8 4 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 8 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 8. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 8 ∧
    (∀ i, i < 20 → anti 28 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 10 → t < 2 ^ 10 → prod gen 10 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C20_8_8_8
