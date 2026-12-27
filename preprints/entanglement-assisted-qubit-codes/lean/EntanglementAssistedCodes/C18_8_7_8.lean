import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[18,8,7;8]]. Qubits 0 to 17 go through the channel;
qubits 18 to 25 are the receiver's halves of 8 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000230301302
  010000000200231330
  001000000113001330
  000100000131331030
  000010000130031313
  000001000111110111
  000000100233011033
  000000010103331203
  000000001011211122
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C18_8_7_8

def gens : List Pauli :=
  [(316417, 169472), (169472, 410113), (647170, 373248), (1421824, 283138),
   (380420, 1148928), (100352, 804356), (3243528, 1389568), (6108160, 805384),
   (255504, 2270208), (173056, 6373904), (8633888, 8126464), (17039360, 5750304),
   (8350784, 18288128), (3083776, 8938048), (60979840, 2013184), (13023232, 34914944),
   (48557312, 56037376), (52891648, 11271424)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(255, 67), (292, 89), (296, 196), (290, 395),
   (352, 154), (479, 0), (416, 151), (304, 334),
   (289, 465)]
def czs : List Pauli :=
  [(67, 188), (89, 381), (196, 492), (395, 169),
   (154, 506), (0, 479), (151, 311), (334, 126),
   (465, 240)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 9 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(147, 379), (379, 488), (110, 289), (289, 335),
   (186, 117), (117, 207), (337, 364), (364, 61),
   (309, 278), (278, 35), (158, 461), (461, 339),
   (484, 162), (162, 326), (201, 295), (295, 494),
   (302, 464), (464, 254)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(62, 167), (502, 209), (462, 188), (399, 41),
   (296, 277), (409, 207), (487, 301), (389, 352),
   (227, 443)]
def czs' : List Pauli :=
  [(167, 153), (209, 295), (188, 370), (41, 422),
   (277, 61), (207, 342), (301, 202), (352, 229),
   (443, 344)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 1), (1, 3), (12, 2),
   (2, 14), (37, 20), (20, 49), (184, 35)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 5), (5, 0), (16, 0),
   (16, 16), (15, 70), (73, 15), (35, 155)]
/-- Products of generators whose channel parts form 8 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 9 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 9 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (131361, 465)

theorem size : gens.length = 18 ∧ 18 + 8 - 18 = 8 := by decide +kernel
theorem small : allBelow 18 (fun i => decide ((gen i).1 < 2 ^ 26) &&
    decide ((gen i).2 < 2 ^ 26)) = true := by decide +kernel
theorem systematic : systematicB 9 gen = true := by decide +kernel
theorem columns : colsB 9 9 (fun i => tail 9 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 9
    (fun i => tail 9 (prod gen 9 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 9 9 (fun i => prod gen 9 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 26 18 gen = true := by decide +kernel
theorem ebits_check : pairsB 18 8 U V = true := by decide +kernel
theorem search : go 9 7 3 CX CZ 9 0 0 0 0 = true := by decide +kernel
theorem search' : go 9 7 4 CX' CZ' 9 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 26 18 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 9 (logical.1 % 2 ^ 9) (logical.2 % 2 ^ 9) ≠ logical) = true := by
  decide +kernel

/-- The 18 generators commute pairwise on the 26 qubits. -/
theorem commute (i : Nat) (hi : i < 18) (j : Nat) (hj : j < 18) :
    anti 26 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 9) (ht : t < 2 ^ 9)
    (h : prod gen 9 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 8 anticommuting pairs, so it needs 8 ebits. -/
theorem ebits (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 8) :
    anti 18 (U k) (V l) = decide (k = l) ∧ anti 18 (U k) (U l) = false ∧
    anti 18 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 18) (h2 : e.2 < 2 ^ 18) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 18 → anti 26 e (gen i) = false) : 7 ≤ weight 18 e :=
  distance_of_check 18 8 9 9 7 3 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 18 ∧ logical.2 < 2 ^ 18 ∧ weight 18 logical = 7 ∧
    (∀ i, i < 18 → anti 26 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 9 → t < 2 ^ 9 → prod gen 9 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C18_8_7_8
