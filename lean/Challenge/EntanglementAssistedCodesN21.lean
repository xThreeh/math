/-!
The entanglement-assisted qubit codes of length 21: the statements, without their proofs.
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

/-! ### The code [[21,3,7;2]] -/

namespace EaCodes.C21_3_7_2

def gens : List Pauli :=
  [(2455553, 209920), (209920, 2509825), (7220226, 242688), (242688, 7182338),
   (2783236, 1853440), (1853440, 3551236), (3647496, 6080512), (6080512, 7036936),
   (2974736, 1853440), (1853440, 3222544), (7461920, 6047744), (6047744, 2987040),
   (3905600, 4436992), (4436992, 7875648), (7816320, 242688), (242688, 7663744),
   (4101376, 6080512), (6080512, 6446336), (3700224, 209920), (209920, 3883520)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0)]

def vs : List (Nat × Nat) :=
  [(0, 1), (0, 3)]

/-- Products of generators whose channel parts form 2 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 10 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 10 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (32930, 458)

/-- The 20 generators commute pairwise on the 23 qubits. -/
theorem commute (i : Nat) (hi : i < 20) (j : Nat) (hj : j < 20) :
    anti 23 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 10) (ht : t < 2 ^ 10)
    (h : prod gen 10 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 2 anticommuting pairs, so it needs 2 ebits. -/
theorem ebits (k : Nat) (hk : k < 2) (l : Nat) (hl : l < 2) :
    anti 21 (U k) (V l) = decide (k = l) ∧ anti 21 (U k) (U l) = false ∧
    anti 21 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 21) (h2 : e.2 < 2 ^ 21) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 20 → anti 23 e (gen i) = false) : 7 ≤ weight 21 e := by
  sorry

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 21 ∧ logical.2 < 2 ^ 21 ∧ weight 21 logical = 7 ∧
    (∀ i, i < 20 → anti 23 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 10 → t < 2 ^ 10 → prod gen 10 s t ≠ logical) := by
  sorry

end EaCodes.C21_3_7_2

/-! ### The code [[21,6,7;5]] -/

namespace EaCodes.C21_6_7_5

def gens : List Pauli :=
  [(3443713, 318464), (4512768, 1069057), (12741634, 416768), (31874048, 274434),
   (626692, 2677760), (580608, 6376452), (6901768, 15159296), (10964992, 21889032),
   (44721168, 6876160), (29944832, 37914640), (45388832, 7803904), (30872576, 37978144),
   (34291776, 12264448), (10167296, 57697344), (12986496, 56041472), (49750016, 61933696),
   (1152256, 58302464), (52011008, 63452416), (39071232, 5810176), (7907328, 36472320)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (2, 1), (3, 2),
   (19, 5)]

def vs : List (Nat × Nat) :=
  [(4, 0), (4, 4), (9, 5), (7, 13),
   (5, 22)]

/-- Products of generators whose channel parts form 5 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 10 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 10 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (1048769, 992)

/-- The 20 generators commute pairwise on the 26 qubits. -/
theorem commute (i : Nat) (hi : i < 20) (j : Nat) (hj : j < 20) :
    anti 26 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 10) (ht : t < 2 ^ 10)
    (h : prod gen 10 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 5 anticommuting pairs, so it needs 5 ebits. -/
theorem ebits (k : Nat) (hk : k < 5) (l : Nat) (hl : l < 5) :
    anti 21 (U k) (V l) = decide (k = l) ∧ anti 21 (U k) (U l) = false ∧
    anti 21 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 21) (h2 : e.2 < 2 ^ 21) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 20 → anti 26 e (gen i) = false) : 7 ≤ weight 21 e := by
  sorry

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 21 ∧ logical.2 < 2 ^ 21 ∧ weight 21 logical = 7 ∧
    (∀ i, i < 20 → anti 26 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 10 → t < 2 ^ 10 → prod gen 10 s t ≠ logical) := by
  sorry

end EaCodes.C21_6_7_5

/-! ### The code [[21,6,11;13]] -/

namespace EaCodes.C21_6_11_13

def gens : List Pauli :=
  [(3260417, 1441792), (1441792, 2605057), (7028738, 638976), (638976, 6455298),
   (16400388, 737280), (17514496, 7405572), (6160392, 24788992), (8011776, 10764296),
   (47611920, 14548992), (90046464, 25722896), (20742176, 61489152), (61489152, 118931488),
   (201965632, 90554368), (308658176, 49020992), (263012480, 380928000), (78938112, 228180096),
   (797622528, 535134208), (1290108928, 359612672), (402014720, 946421760), (48840704, 1881080320),
   (2563097600, 395673600), (6963953664, 223364096), (110823424, 3831611392), (2271330304, 5410310144),
   (11862904832, 7639302144), (1675001856, 11354181632), (810000384, 3606708224), (3464101888, 5062369280)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0), (6, 0), (0, 6),
   (23, 10), (10, 29), (114, 63), (63, 77),
   (445, 181), (181, 264), (1195, 95), (1268, 1195),
   (6223, 2817)]

def vs : List (Nat × Nat) :=
  [(0, 1), (0, 3), (2, 9), (11, 2),
   (40, 12), (51, 34), (55, 180), (241, 8),
   (736, 226), (514, 736), (2250, 565), (1694, 2720),
   (2817, 4942)]

/-- Products of generators whose channel parts form 13 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 14 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 14 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (1314253, 8520)

/-- The 28 generators commute pairwise on the 34 qubits. -/
theorem commute (i : Nat) (hi : i < 28) (j : Nat) (hj : j < 28) :
    anti 34 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 14) (ht : t < 2 ^ 14)
    (h : prod gen 14 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 13 anticommuting pairs, so it needs 13 ebits. -/
theorem ebits (k : Nat) (hk : k < 13) (l : Nat) (hl : l < 13) :
    anti 21 (U k) (V l) = decide (k = l) ∧ anti 21 (U k) (U l) = false ∧
    anti 21 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 11 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 21) (h2 : e.2 < 2 ^ 21) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 28 → anti 34 e (gen i) = false) : 11 ≤ weight 21 e := by
  sorry

/-- An error on exactly 11 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 11. -/
theorem distance_attained : logical.1 < 2 ^ 21 ∧ logical.2 < 2 ^ 21 ∧ weight 21 logical = 11 ∧
    (∀ i, i < 28 → anti 34 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 14 → t < 2 ^ 14 → prod gen 14 s t ≠ logical) := by
  sorry

end EaCodes.C21_6_11_13

/-! ### The code [[21,7,8;8]] -/

namespace EaCodes.C21_7_8_8

def gens : List Pauli :=
  [(3203073, 83968), (83968, 3254273), (6203394, 2473984), (2473984, 8087554),
   (10252292, 280576), (17057792, 1587204), (52901896, 6590464), (98865152, 4433928),
   (6916112, 13668352), (13668352, 28907536), (6909984, 87300096), (20191232, 48064544),
   (172191808, 15732736), (351277056, 28532800), (110237824, 354748416), (35981312, 179769472),
   (41564416, 361076736), (92641280, 192913664), (472891904, 410042368), (242270208, 274661888),
   (355374080, 408240128), (534069248, 276550656)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 1), (4, 0), (0, 4),
   (8, 6), (6, 14), (89, 7), (7, 94)]

def vs : List (Nat × Nat) :=
  [(0, 1), (1, 3), (18, 2), (20, 18),
   (18, 37), (55, 18), (9, 160), (169, 9)]

/-- Products of generators whose channel parts form 8 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 11 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 11 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (526134, 0)

/-- The 22 generators commute pairwise on the 29 qubits. -/
theorem commute (i : Nat) (hi : i < 22) (j : Nat) (hj : j < 22) :
    anti 29 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 11) (ht : t < 2 ^ 11)
    (h : prod gen 11 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 8 anticommuting pairs, so it needs 8 ebits. -/
theorem ebits (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 8) :
    anti 21 (U k) (V l) = decide (k = l) ∧ anti 21 (U k) (U l) = false ∧
    anti 21 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 8 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 21) (h2 : e.2 < 2 ^ 21) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 22 → anti 29 e (gen i) = false) : 8 ≤ weight 21 e := by
  sorry

/-- An error on exactly 8 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 8. -/
theorem distance_attained : logical.1 < 2 ^ 21 ∧ logical.2 < 2 ^ 21 ∧ weight 21 logical = 8 ∧
    (∀ i, i < 22 → anti 29 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 11 → t < 2 ^ 11 → prod gen 11 s t ≠ logical) := by
  sorry

end EaCodes.C21_7_8_8
