import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[18,7,7;7]]. Qubits 0 to 17 go through the channel;
qubits 18 to 24 are the receiver's halves of 7 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000311211233
  010000000221131011
  001000000231121333
  000100000311321012
  000010000302101231
  000001000120001132
  000000100111110111
  000000010032331123
  000000001303221021
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C18_7_7_7

def gens : List Pauli :=
  [(486913, 233984), (758272, 64513), (489474, 534016), (9728, 482818),
   (2087940, 1025536), (3909120, 555524), (613896, 1716736), (1454592, 2583560),
   (7557648, 2984448), (13470208, 3856400), (29999648, 3343360), (12518400, 18007584),
   (1293888, 7077888), (1835008, 12303936), (27980928, 211968), (6241280, 16894080),
   (27937536, 7944704), (6633984, 26702080)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(102, 287), (107, 166), (223, 400), (343, 393),
   (333, 398), (447, 0), (241, 21), (458, 437),
   (378, 173)]
def czs : List Pauli :=
  [(287, 377), (166, 205), (400, 335), (393, 222),
   (398, 195), (0, 447), (21, 228), (437, 127),
   (173, 471)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 9 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(430, 427), (427, 5), (87, 34), (34, 117),
   (241, 437), (437, 324), (484, 136), (136, 364),
   (457, 423), (423, 110), (286, 100), (100, 378),
   (139, 499), (499, 376), (217, 327), (327, 414),
   (311, 423), (423, 144)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(3, 469), (176, 467), (159, 436), (248, 9),
   (482, 68), (122, 375), (126, 224), (384, 349),
   (236, 469)]
def czs' : List Pauli :=
  [(469, 470), (467, 355), (436, 299), (9, 241),
   (68, 422), (375, 269), (224, 158), (349, 221),
   (469, 313)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (6, 3), (5, 6),
   (23, 14), (25, 23), (34, 16)]
def vs : List (Nat × Nat) :=
  [(0, 2), (3, 0), (11, 1), (7, 9),
   (66, 8), (8, 74), (16, 50)]
/-- Products of generators whose channel parts form 7 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 9 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 9 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (196784, 280)

theorem size : gens.length = 18 ∧ 18 + 7 - 18 = 7 := by decide +kernel
theorem small : allBelow 18 (fun i => decide ((gen i).1 < 2 ^ 25) &&
    decide ((gen i).2 < 2 ^ 25)) = true := by decide +kernel
theorem systematic : systematicB 9 gen = true := by decide +kernel
theorem columns : colsB 9 9 (fun i => tail 9 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 9
    (fun i => tail 9 (prod gen 9 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 9 9 (fun i => prod gen 9 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 25 18 gen = true := by decide +kernel
theorem ebits_check : pairsB 18 7 U V = true := by decide +kernel
theorem search : go 9 7 3 CX CZ 9 0 0 0 0 = true := by decide +kernel
theorem search' : go 9 7 4 CX' CZ' 9 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 25 18 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 9 (logical.1 % 2 ^ 9) (logical.2 % 2 ^ 9) ≠ logical) = true := by
  decide +kernel

/-- The 18 generators commute pairwise on the 25 qubits. -/
theorem commute (i : Nat) (hi : i < 18) (j : Nat) (hj : j < 18) :
    anti 25 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 9) (ht : t < 2 ^ 9)
    (h : prod gen 9 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 7 anticommuting pairs, so it needs 7 ebits. -/
theorem ebits (k : Nat) (hk : k < 7) (l : Nat) (hl : l < 7) :
    anti 18 (U k) (V l) = decide (k = l) ∧ anti 18 (U k) (U l) = false ∧
    anti 18 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 18) (h2 : e.2 < 2 ^ 18) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 18 → anti 25 e (gen i) = false) : 7 ≤ weight 18 e :=
  distance_of_check 18 7 9 9 7 3 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 18 ∧ logical.2 < 2 ^ 18 ∧ weight 18 logical = 7 ∧
    (∀ i, i < 18 → anti 25 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 9 → t < 2 ^ 9 → prod gen 9 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C18_7_7_7
