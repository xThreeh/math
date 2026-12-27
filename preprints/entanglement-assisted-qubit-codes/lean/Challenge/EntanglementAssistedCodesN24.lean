/-!
The entanglement-assisted qubit codes of length 24: the statements, without their proofs.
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

/-! ### The code [[24,6,12;14]] -/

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

/-- The 32 generators commute pairwise on the 38 qubits. -/
theorem commute (i : Nat) (hi : i < 32) (j : Nat) (hj : j < 32) :
    anti 38 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 16) (ht : t < 2 ^ 16)
    (h : prod gen 16 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 14 anticommuting pairs, so it needs 14 ebits. -/
theorem ebits (k : Nat) (hk : k < 14) (l : Nat) (hl : l < 14) :
    anti 24 (U k) (V l) = decide (k = l) ∧ anti 24 (U k) (U l) = false ∧
    anti 24 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 12 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 24) (h2 : e.2 < 2 ^ 24) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 32 → anti 38 e (gen i) = false) : 12 ≤ weight 24 e := by
  sorry

/-- An error on exactly 12 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 12. -/
theorem distance_attained : logical.1 < 2 ^ 24 ∧ logical.2 < 2 ^ 24 ∧ weight 24 logical = 12 ∧
    (∀ i, i < 32 → anti 38 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 16 → t < 2 ^ 16 → prod gen 16 s t ≠ logical) := by
  sorry

end EaCodes.C24_6_12_14

/-! ### The code [[24,7,12;15]] -/

namespace EaCodes.C24_7_12_15

def gens : List Pauli :=
  [(27000833, 13697024), (13697024, 21823489), (53411842, 2359296), (2359296, 51052546),
   (118292484, 8126464), (8126464, 124846084), (158072840, 33488896), (436142080, 9633800),
   (121241616, 260767744), (126550016, 280035344), (1050083360, 345243648), (345243648, 973275168),
   (1169555520, 256442368), (2269708288, 318701632), (1878917248, 2667577344), (520093696, 1761476736),
   (5055185152, 2321743872), (15475081216, 1999831296), (2292711936, 4295426048), (7919304704, 8601403904),
   (30045504512, 9666887680), (13156548608, 33938932736), (65245087744, 29721362432), (89850904576, 15357511680),
   (141885050880, 28972482560), (24677515264, 169381138432), (16502562816, 43223613440), (35573202944, 116500275200),
   (346361905152, 39849426944), (75282907136, 390371295232), (541505323008, 146573754368), (185362677760, 305550950400)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0), (6, 0), (9, 1),
   (8, 9), (32, 30), (83, 0), (0, 83),
   (468, 23), (451, 468), (1085, 879), (3584, 1824),
   (1824, 2336), (5077, 1320), (25802, 2636)]

def vs : List (Nat × Nat) :=
  [(0, 1), (0, 3), (0, 6), (20, 4),
   (4, 16), (30, 62), (15, 178), (238, 15),
   (521, 82), (390, 588), (879, 1874), (8650, 965),
   (11279, 9962), (1320, 5885), (2636, 28294)]

/-- Products of generators whose channel parts form 15 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 16 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 16 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (6325009, 25667)

/-- The 32 generators commute pairwise on the 39 qubits. -/
theorem commute (i : Nat) (hi : i < 32) (j : Nat) (hj : j < 32) :
    anti 39 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 16) (ht : t < 2 ^ 16)
    (h : prod gen 16 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 15 anticommuting pairs, so it needs 15 ebits. -/
theorem ebits (k : Nat) (hk : k < 15) (l : Nat) (hl : l < 15) :
    anti 24 (U k) (V l) = decide (k = l) ∧ anti 24 (U k) (U l) = false ∧
    anti 24 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 12 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 24) (h2 : e.2 < 2 ^ 24) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 32 → anti 39 e (gen i) = false) : 12 ≤ weight 24 e := by
  sorry

/-- An error on exactly 12 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 12. -/
theorem distance_attained : logical.1 < 2 ^ 24 ∧ logical.2 < 2 ^ 24 ∧ weight 24 logical = 12 ∧
    (∀ i, i < 32 → anti 39 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 16 → t < 2 ^ 16 → prod gen 16 s t ≠ logical) := by
  sorry

end EaCodes.C24_7_12_15

/-! ### The code [[24,8,11;14]] -/

namespace EaCodes.C24_8_11_14

def gens : List Pauli :=
  [(28180481, 4915200), (38469632, 15007745), (13205506, 22020096), (22020096, 60391426),
   (70189060, 14123008), (215449600, 16285700), (350388232, 39190528), (240517120, 297041928),
   (774963216, 294191104), (2055798784, 330825744), (58425376, 116457472), (133234688, 160071712),
   (522747968, 746979328), (92667904, 1420722240), (2308604032, 306610176), (4635131904, 299630720),
   (1528267008, 2157838336), (2778595328, 6719897856), (9663447552, 6698532864), (8158150656, 13266518528),
   (21432140800, 366247936), (40262467584, 195036160), (137172355072, 10497392640), (29287874560, 69318051840),
   (5580886016, 26090799104), (33204338688, 60440416256), (167029317632, 126456823808), (87248470016, 252125061120),
   (268105007104, 103677755392), (121528713216, 164330782720)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (4, 0), (4, 4),
   (15, 2), (16, 8), (24, 16), (132, 11),
   (11, 143), (681, 289), (1184, 27), (27, 1211),
   (4085, 1777), (9734, 7013)]

def vs : List (Nat × Nat) :=
  [(2, 0), (3, 2), (34, 3), (7, 33),
   (2, 13), (107, 37), (37, 78), (274, 23),
   (385, 281), (289, 904), (4401, 796), (5773, 4394),
   (1777, 2308), (7013, 15715)]

/-- Products of generators whose channel parts form 14 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 15 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 15 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (4219013, 9903)

/-- The 30 generators commute pairwise on the 38 qubits. -/
theorem commute (i : Nat) (hi : i < 30) (j : Nat) (hj : j < 30) :
    anti 38 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 15) (ht : t < 2 ^ 15)
    (h : prod gen 15 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 14 anticommuting pairs, so it needs 14 ebits. -/
theorem ebits (k : Nat) (hk : k < 14) (l : Nat) (hl : l < 14) :
    anti 24 (U k) (V l) = decide (k = l) ∧ anti 24 (U k) (U l) = false ∧
    anti 24 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 11 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 24) (h2 : e.2 < 2 ^ 24) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 30 → anti 38 e (gen i) = false) : 11 ≤ weight 24 e := by
  sorry

/-- An error on exactly 11 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 11. -/
theorem distance_attained : logical.1 < 2 ^ 24 ∧ logical.2 < 2 ^ 24 ∧ weight 24 logical = 11 ∧
    (∀ i, i < 30 → anti 38 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 15 → t < 2 ^ 15 → prod gen 15 s t ≠ logical) := by
  sorry

end EaCodes.C24_8_11_14
