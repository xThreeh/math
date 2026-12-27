/-!
The entanglement-assisted qubit codes of length 22: the statements, without their proofs.
-/

namespace EaCodes

abbrev Pauli := Nat × Nat

/-- Parity of `f 0, ..., f (k - 1)`. -/
def par : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, f => (par k f ^^ f k)

/-- How many of `f 0, ..., f (k - 1)` are true. -/
def count : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => count k f + (bif f k then 1 else 0)

/-- Whether two operators anticommute on the first `n` qubits. -/
def anti (n : Nat) (a b : Pauli) : Bool :=
  par n (fun q => ((a.1.testBit q && b.2.testBit q) ^^ (a.2.testBit q && b.1.testBit q)))

/-- Product, up to phase. -/
def mul (a b : Pauli) : Pauli := (a.1 ^^^ b.1, a.2 ^^^ b.2)

/-- Number of the first `n` qubits on which the operator is not the identity. -/
def weight (n : Nat) (a : Pauli) : Nat := count n (fun q => (a.1.testBit q || a.2.testBit q))

def pick (b : Bool) (a : Pauli) : Pauli := bif b then a else (0, 0)

/-- Product of the generators `g (2 l)` for the bits `l` of `s` and `g (2 l + 1)` for those of `t`. -/
def prod (g : Nat → Pauli) : Nat → Nat → Nat → Pauli
  | 0, _, _ => (0, 0)
  | k + 1, s, t =>
    mul (prod g k s t) (mul (pick (s.testBit k) (g (2 * k))) (pick (t.testBit k) (g (2 * k + 1))))

end EaCodes

/-! ### The code [[22,6,10;12]] -/

namespace EaCodes.C22_6_10_12

def gens : List Pauli :=
  [(6914049, 3702784), (12091392, 1114113), (7618562, 11419648), (3031040, 5898242),
   (26034180, 1818624), (47955968, 1474564), (11632648, 24576000), (11993088, 63340552),
   (114016272, 36536320), (57507840, 86392848), (153845792, 70369280), (103923712, 203046944),
   (397705280, 16072704), (20267008, 344047680), (747585664, 76382208), (72187904, 675463296),
   (1086963968, 165789696), (144818176, 1269301504), (2662629888, 2039922688), (6364250112, 1734492672),
   (8928723968, 1530691584), (1480359936, 9899410432), (22956032, 4662837248), (376258560, 2545092608),
   (10793930752, 12693618688), (14849490944, 8393265152), (8803213312, 5504942080), (1222557696, 11880931328)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (4, 1), (1, 5),
   (27, 12), (40, 22), (93, 11), (188, 12),
   (284, 62), (587, 492), (492, 935), (1126, 326)]

def vs : List (Nat × Nat) :=
  [(0, 2), (3, 0), (8, 3), (11, 8),
   (12, 23), (22, 62), (11, 86), (12, 176),
   (62, 290), (65, 2120), (2057, 65), (326, 1312)]

/-- Products of generators whose channel parts form 12 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 14 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 14 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (1049948, 2101254)

/-- The 28 generators commute pairwise on the 34 qubits. -/
theorem commute (i : Nat) (hi : i < 28) (j : Nat) (hj : j < 28) :
    anti 34 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 14) (ht : t < 2 ^ 14)
    (h : prod gen 14 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 12 anticommuting pairs, so it needs 12 ebits. -/
theorem ebits (k : Nat) (hk : k < 12) (l : Nat) (hl : l < 12) :
    anti 22 (U k) (V l) = decide (k = l) ∧ anti 22 (U k) (U l) = false ∧
    anti 22 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 10 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 22) (h2 : e.2 < 2 ^ 22) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 28 → anti 34 e (gen i) = false) : 10 ≤ weight 22 e := by
  sorry

/-- An error on exactly 10 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 10. -/
theorem distance_attained : logical.1 < 2 ^ 22 ∧ logical.2 < 2 ^ 22 ∧ weight 22 logical = 10 ∧
    (∀ i, i < 28 → anti 34 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 14 → t < 2 ^ 14 → prod gen 14 s t ≠ logical) := by
  sorry

end EaCodes.C22_6_10_12

/-! ### The code [[22,10,8;10]] -/

namespace EaCodes.C22_10_8_10

def gens : List Pauli :=
  [(7061505, 1374208), (9762816, 4143105), (1691650, 11479040), (3090432, 7796738),
   (24973316, 1243136), (43186176, 3139588), (5134344, 45330432), (11776000, 25028616),
   (67811344, 45959168), (138233856, 24637456), (2926624, 135524352), (1306624, 71260192),
   (269838400, 36417536), (539734016, 20895808), (87214208, 581906432), (170864640, 291371136),
   (1412739328, 573523968), (2821670912, 287045888), (273117696, 2856110080), (549242880, 1429977600),
   (1412639744, 2686244864), (2820462592, 1345319936)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (5, 0), (0, 5),
   (25, 0), (0, 25), (75, 0), (0, 75),
   (460, 0), (0, 460)]

def vs : List (Nat × Nat) :=
  [(0, 2), (2, 0), (0, 11), (11, 0),
   (0, 32), (32, 0), (0, 149), (149, 0),
   (0, 756), (756, 0)]

/-- Products of generators whose channel parts form 10 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 11 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 11 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (2621842, 1032)

/-- The 22 generators commute pairwise on the 32 qubits. -/
theorem commute (i : Nat) (hi : i < 22) (j : Nat) (hj : j < 22) :
    anti 32 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 11) (ht : t < 2 ^ 11)
    (h : prod gen 11 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 10 anticommuting pairs, so it needs 10 ebits. -/
theorem ebits (k : Nat) (hk : k < 10) (l : Nat) (hl : l < 10) :
    anti 22 (U k) (V l) = decide (k = l) ∧ anti 22 (U k) (U l) = false ∧
    anti 22 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 8 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 22) (h2 : e.2 < 2 ^ 22) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 22 → anti 32 e (gen i) = false) : 8 ≤ weight 22 e := by
  sorry

/-- An error on exactly 8 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 8. -/
theorem distance_attained : logical.1 < 2 ^ 22 ∧ logical.2 < 2 ^ 22 ∧ weight 22 logical = 8 ∧
    (∀ i, i < 22 → anti 32 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 11 → t < 2 ^ 11 → prod gen 11 s t ≠ logical) := by
  sorry

end EaCodes.C22_10_8_10
