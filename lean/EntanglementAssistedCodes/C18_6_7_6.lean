import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[18,6,7;6]]. Qubits 0 to 17 go through the channel;
qubits 18 to 23 are the receiver's halves of 6 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000202221131
  010000000223101212
  001000000011222213
  000100000121023122
  000010000122212310
  000001000132120221
  000000100221312021
  000000010212132102
  000000001310211222
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C18_6_7_6

def gens : List Pauli :=
  [(507905, 80384), (80384, 457217), (874498, 429568), (2002432, 251394),
   (3869700, 454656), (7794688, 392196), (51720, 2581504), (484352, 4697608),
   (369168, 842752), (318464, 1146384), (661024, 633856), (1682432, 1292832),
   (11941952, 2971136), (7165440, 13856320), (3716224, 2255360), (7498240, 4382336),
   (11560704, 3117568), (7311872, 14152960)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(251, 451), (478, 122), (253, 179), (439, 341),
   (381, 173), (471, 220), (431, 310), (382, 361),
   (491, 398)]
def czs : List Pauli :=
  [(451, 312), (122, 420), (179, 78), (341, 226),
   (173, 464), (220, 267), (310, 153), (361, 23),
   (398, 101)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 9 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(14, 310), (310, 312), (265, 173), (173, 420),
   (448, 398), (398, 78), (152, 122), (122, 226),
   (19, 451), (451, 464), (98, 361), (361, 267),
   (69, 220), (220, 153), (164, 179), (179, 23),
   (304, 341), (341, 101)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(480, 434), (172, 157), (390, 327), (101, 110),
   (209, 457), (267, 171), (284, 376), (90, 214),
   (51, 309)]
def czs' : List Pauli :=
  [(434, 82), (157, 49), (327, 193), (110, 11),
   (457, 280), (171, 416), (376, 100), (214, 140),
   (309, 262)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1), (2, 3), (5, 3),
   (6, 5), (95, 1)]
def vs : List (Nat × Nat) :=
  [(0, 1), (17, 1), (1, 16), (8, 1),
   (1, 9), (1, 94)]
/-- Products of generators whose channel parts form 6 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 9 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 9 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (33096, 196932)

theorem size : gens.length = 18 ∧ 18 + 6 - 18 = 6 := by decide +kernel
theorem small : allBelow 18 (fun i => decide ((gen i).1 < 2 ^ 24) &&
    decide ((gen i).2 < 2 ^ 24)) = true := by decide +kernel
theorem systematic : systematicB 9 gen = true := by decide +kernel
theorem columns : colsB 9 9 (fun i => tail 9 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 9
    (fun i => tail 9 (prod gen 9 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 9 9 (fun i => prod gen 9 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 24 18 gen = true := by decide +kernel
theorem ebits_check : pairsB 18 6 U V = true := by decide +kernel
theorem search : go 9 7 3 CX CZ 9 0 0 0 0 = true := by decide +kernel
theorem search' : go 9 7 4 CX' CZ' 9 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 24 18 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 9 (logical.1 % 2 ^ 9) (logical.2 % 2 ^ 9) ≠ logical) = true := by
  decide +kernel

/-- The 18 generators commute pairwise on the 24 qubits. -/
theorem commute (i : Nat) (hi : i < 18) (j : Nat) (hj : j < 18) :
    anti 24 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 9) (ht : t < 2 ^ 9)
    (h : prod gen 9 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 6 anticommuting pairs, so it needs 6 ebits. -/
theorem ebits (k : Nat) (hk : k < 6) (l : Nat) (hl : l < 6) :
    anti 18 (U k) (V l) = decide (k = l) ∧ anti 18 (U k) (U l) = false ∧
    anti 18 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 18) (h2 : e.2 < 2 ^ 18) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 18 → anti 24 e (gen i) = false) : 7 ≤ weight 18 e :=
  distance_of_check 18 6 9 9 7 3 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 18 ∧ logical.2 < 2 ^ 18 ∧ weight 18 logical = 7 ∧
    (∀ i, i < 18 → anti 24 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 9 → t < 2 ^ 9 → prod gen 9 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C18_6_7_6
