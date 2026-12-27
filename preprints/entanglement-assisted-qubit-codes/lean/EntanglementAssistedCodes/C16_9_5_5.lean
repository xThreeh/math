import EntanglementAssistedCodes.Basic
/-
An entanglement-assisted qubit code [[16,9,5;5]]. Qubits 0 to 15 go through the channel;
qubits 16 to 20 are the receiver's halves of 5 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  1000001322331001
  0100002320133322
  0010003112303222
  0001003102312332
  0000101010110101
  0000011111001010
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C16_9_5_5

def gens : List Pauli :=
  [(105665, 3968), (3968, 103233), (146562, 63936), (326080, 50498),
   (71108, 259648), (259648, 451460), (748744, 128576), (390720, 563848),
   (896336, 720896), (851968, 437584), (1987552, 458752), (327680, 1922016)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(51, 14), (44, 3), (55, 3), (45, 13),
   (18, 13), (24, 3), (41, 14), (20, 14),
   (38, 14), (31, 14)]
def czs : List Pauli :=
  [(14, 61), (3, 47), (3, 52), (13, 32),
   (13, 31), (3, 27), (14, 39), (14, 26),
   (14, 40), (14, 17)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 6 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(9, 19), (19, 26), (35, 57), (57, 26),
   (52, 57), (57, 13), (15, 57), (57, 54),
   (20, 57), (57, 45), (53, 19), (19, 38)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(20, 63), (43, 33), (60, 0), (23, 30),
   (11, 63), (56, 30), (51, 0), (13, 33),
   (46, 30), (38, 33)]
def czs' : List Pauli :=
  [(63, 43), (33, 10), (0, 60), (30, 9),
   (63, 52), (30, 38), (0, 51), (33, 44),
   (30, 48), (33, 7)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (0, 2), (11, 1),
   (42, 6)]
def vs : List (Nat × Nat) :=
  [(0, 1), (5, 1), (6, 5), (1, 10),
   (6, 44)]
/-- Products of generators whose channel parts form 5 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 6 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 6 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (16422, 14)

theorem size : gens.length = 12 ∧ 16 + 5 - 12 = 9 := by decide +kernel
theorem small : allBelow 12 (fun i => decide ((gen i).1 < 2 ^ 21) &&
    decide ((gen i).2 < 2 ^ 21)) = true := by decide +kernel
theorem systematic : systematicB 6 gen = true := by decide +kernel
theorem columns : colsB 6 10 (fun i => tail 6 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 6
    (fun i => tail 10 (prod gen 6 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 6 10 (fun i => prod gen 6 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 21 12 gen = true := by decide +kernel
theorem ebits_check : pairsB 16 5 U V = true := by decide +kernel
theorem search : go 6 5 4 CX CZ 10 0 0 0 0 = true := by decide +kernel
theorem search' : go 6 5 5 CX' CZ' 10 0 0 0 0 = true := by decide +kernel
theorem logical_check : commuteWithB 21 12 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 6 (logical.1 % 2 ^ 6) (logical.2 % 2 ^ 6) ≠ logical) = true := by
  decide +kernel

/-- The 12 generators commute pairwise on the 21 qubits. -/
theorem commute (i : Nat) (hi : i < 12) (j : Nat) (hj : j < 12) :
    anti 21 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 6) (ht : t < 2 ^ 6)
    (h : prod gen 6 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 5 anticommuting pairs, so it needs 5 ebits. -/
theorem ebits (k : Nat) (hk : k < 5) (l : Nat) (hl : l < 5) :
    anti 16 (U k) (V l) = decide (k = l) ∧ anti 16 (U k) (U l) = false ∧
    anti 16 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 5 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 16) (h2 : e.2 < 2 ^ 16) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 12 → anti 21 e (gen i) = false) : 5 ≤ weight 16 e :=
  distance_of_check 16 5 6 10 5 4 5 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 5 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 5. -/
theorem distance_attained : logical.1 < 2 ^ 16 ∧ logical.2 < 2 ^ 16 ∧ weight 16 logical = 5 ∧
    (∀ i, i < 12 → anti 21 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 6 → t < 2 ^ 6 → prod gen 6 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C16_9_5_5
