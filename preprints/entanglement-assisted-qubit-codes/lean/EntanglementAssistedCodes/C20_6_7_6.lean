import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[20,6,7;6]]. Qubits 0 to 19 go through the channel;
qubits 20 to 25 are the receiver's halves of 6 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  10000000000112311032
  01000000002021131103
  00100000001111110111
  00010000003310031121
  00001000002232001320
  00000100002001021212
  00000010000232131231
  00000001000200111113
  00000000102330221301
  00000000013312121010
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C20_6_7_6

def gens : List Pauli :=
  [(1431553, 811008), (811008, 1685505), (3923970, 1610752), (7902208, 226306),
   (2030596, 2097152), (2097152, 6224900), (13343752, 6589440), (29658112, 3084296),
   (2297872, 9845760), (16137216, 18164752), (45424672, 33195008), (1737728, 45065248),
   (44945472, 24557568), (9877504, 62613568), (42975360, 31983616), (6817792, 44550272),
   (45816064, 28498944), (5430272, 46777600), (38100480, 25209856), (27307008, 42332672)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(310, 826), (213, 984), (527, 338), (631, 593),
   (966, 257), (933, 874), (1019, 0), (238, 368),
   (700, 89), (365, 163)]
def czs : List Pauli :=
  [(826, 524), (984, 781), (338, 861), (593, 38),
   (257, 711), (874, 207), (0, 1019), (368, 414),
   (89, 741), (163, 462)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 10 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(982, 21), (21, 963), (816, 330), (330, 634),
   (709, 812), (812, 489), (768, 719), (719, 463),
   (158, 38), (38, 184), (541, 354), (354, 895),
   (732, 188), (188, 608), (892, 553), (553, 341),
   (147, 480), (480, 371), (75, 561), (561, 634)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(429, 649), (811, 58), (168, 93), (574, 206),
   (946, 577), (886, 1012), (1007, 298), (29, 328),
   (429, 294), (611, 652)]
def czs' : List Pauli :=
  [(649, 804), (58, 785), (93, 245), (206, 752),
   (577, 499), (1012, 130), (298, 709), (328, 341),
   (294, 139), (652, 239)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1), (2, 3), (12, 7),
   (11, 12), (55, 23)]
def vs : List (Nat × Nat) :=
  [(0, 1), (5, 0), (3, 4), (19, 0),
   (12, 20), (23, 32)]
/-- Products of generators whose channel parts form 6 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 10 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 10 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (294960, 393288)

theorem size : gens.length = 20 ∧ 20 + 6 - 20 = 6 := by decide +kernel
theorem small : allBelow 20 (fun i => decide ((gen i).1 < 2 ^ 26) &&
    decide ((gen i).2 < 2 ^ 26)) = true := by decide +kernel
theorem systematic : systematicB 10 gen = true := by decide +kernel
theorem columns : colsB 10 10 (fun i => tail 10 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 10
    (fun i => tail 10 (prod gen 10 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 10 10 (fun i => prod gen 10 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 26 20 gen = true := by decide +kernel
theorem ebits_check : pairsB 20 6 U V = true := by decide +kernel
theorem search : go 10 7 3 CX CZ 10 0 0 0 0 = true := by decide +kernel
theorem search' : go 10 7 4 CX' CZ' 10 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 26 20 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 10 (logical.1 % 2 ^ 10) (logical.2 % 2 ^ 10) ≠ logical) = true := by
  decide +kernel

/-- The 20 generators commute pairwise on the 26 qubits. -/
theorem commute (i : Nat) (hi : i < 20) (j : Nat) (hj : j < 20) :
    anti 26 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 10) (ht : t < 2 ^ 10)
    (h : prod gen 10 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 6 anticommuting pairs, so it needs 6 ebits. -/
theorem ebits (k : Nat) (hk : k < 6) (l : Nat) (hl : l < 6) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 20 → anti 26 e (gen i) = false) : 7 ≤ weight 20 e :=
  distance_of_check 20 6 10 10 7 3 4 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 7 ∧
    (∀ i, i < 20 → anti 26 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 10 → t < 2 ^ 10 → prod gen 10 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C20_6_7_6
