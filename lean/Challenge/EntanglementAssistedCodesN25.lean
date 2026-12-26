/-!
The entanglement-assisted qubit codes of length 25: the statements, without their proofs.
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

/-! ### The code [[25,6,9;9]] -/

namespace EaCodes.C25_6_9_9

def gens : List Pauli :=
  [(46759937, 13451264), (114114560, 311297), (207699970, 16744448), (50298880, 144621570),
   (13139972, 48480256), (48480256, 69943300), (373440520, 12075008), (616054784, 16384008),
   (428933136, 573161472), (36290560, 498647056), (1103560736, 342360064), (342360064, 2007957536),
   (1510817856, 1854849024), (1217314816, 310607936), (3379806336, 580648960), (7023099904, 1575993472),
   (1048117504, 3936092160), (2124152832, 5719261440), (12729025024, 6595035136), (6930579456, 11973542400),
   (11149460480, 12709904384), (16468000768, 6159238144), (12022564864, 6502940672), (6469386240, 12029446144),
   (15222820864, 16785948672), (14739128320, 3520892928), (13100720128, 11294261248), (11327815680, 4729987072)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (1, 1), (3, 1), (8, 1),
   (1, 9), (32, 18), (184, 19), (171, 184),
   (938, 264)]

def vs : List (Nat × Nat) :=
  [(4, 0), (1, 4), (1, 2), (1, 22),
   (31, 0), (18, 50), (258, 56), (56, 314),
   (264, 674)]

/-- Products of generators whose channel parts form 9 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 14 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 14 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (16793264, 11776)

/-- The 28 generators commute pairwise on the 34 qubits. -/
theorem commute (i : Nat) (hi : i < 28) (j : Nat) (hj : j < 28) :
    anti 34 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 14) (ht : t < 2 ^ 14)
    (h : prod gen 14 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 9 anticommuting pairs, so it needs 9 ebits. -/
theorem ebits (k : Nat) (hk : k < 9) (l : Nat) (hl : l < 9) :
    anti 25 (U k) (V l) = decide (k = l) ∧ anti 25 (U k) (U l) = false ∧
    anti 25 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 9 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 25) (h2 : e.2 < 2 ^ 25) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 28 → anti 34 e (gen i) = false) : 9 ≤ weight 25 e := by
  sorry

/-- An error on exactly 9 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 9. -/
theorem distance_attained : logical.1 < 2 ^ 25 ∧ logical.2 < 2 ^ 25 ∧ weight 25 logical = 9 ∧
    (∀ i, i < 28 → anti 34 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 14 → t < 2 ^ 14 → prod gen 14 s t ≠ logical) := by
  sorry

end EaCodes.C25_6_9_9

/-! ### The code [[25,6,10;11]] -/

namespace EaCodes.C25_6_10_11

def gens : List Pauli :=
  [(57245697, 21790720), (88899584, 2424833), (28606466, 71073792), (3964928, 59244546),
   (214237188, 74088448), (510296064, 45056004), (54394888, 220626944), (86409216, 303595528),
   (567640080, 252018688), (1090879488, 349175824), (359890976, 959479808), (791707648, 1749221408),
   (4291821632, 178618368), (849707008, 2541060160), (4545511552, 506331136), (439222272, 4508942464),
   (9103704320, 7223410688), (24470388736, 8389853440), (14278427136, 19682623488), (3979149312, 15470854656),
   (46507721728, 23010869248), (5092802560, 50190976000), (16552429568, 3446931456), (20224147456, 5166204928),
   (63131389952, 50560794624), (41031335936, 30656434176), (24024588288, 9452388352), (17908105216, 34335760384),
   (43526602752, 2669248512), (20486651904, 36733370368)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (6, 1), (7, 6),
   (25, 2), (2, 27), (80, 29), (142, 9),
   (305, 194), (194, 499), (1787, 243)]

def vs : List (Nat × Nat) :=
  [(0, 2), (2, 0), (11, 0), (0, 11),
   (44, 12), (57, 46), (29, 77), (9, 135),
   (82, 711), (932, 144), (243, 1544)]

/-- Products of generators whose channel parts form 11 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 15 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 15 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (18890242, 4207650)

/-- The 30 generators commute pairwise on the 36 qubits. -/
theorem commute (i : Nat) (hi : i < 30) (j : Nat) (hj : j < 30) :
    anti 36 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 15) (ht : t < 2 ^ 15)
    (h : prod gen 15 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 11 anticommuting pairs, so it needs 11 ebits. -/
theorem ebits (k : Nat) (hk : k < 11) (l : Nat) (hl : l < 11) :
    anti 25 (U k) (V l) = decide (k = l) ∧ anti 25 (U k) (U l) = false ∧
    anti 25 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 10 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 25) (h2 : e.2 < 2 ^ 25) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 30 → anti 36 e (gen i) = false) : 10 ≤ weight 25 e := by
  sorry

/-- An error on exactly 10 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 10. -/
theorem distance_attained : logical.1 < 2 ^ 25 ∧ logical.2 < 2 ^ 25 ∧ weight 25 logical = 10 ∧
    (∀ i, i < 30 → anti 36 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 15 → t < 2 ^ 15 → prod gen 15 s t ≠ logical) := by
  sorry

end EaCodes.C25_6_10_11

/-! ### The code [[25,7,9;10]] -/

namespace EaCodes.C25_7_9_10

def gens : List Pauli :=
  [(39026689, 7979008), (7979008, 36323329), (95272962, 62111744), (196329472, 35520514),
   (40321028, 177487872), (43270144, 83034116), (329859080, 9289728), (546160640, 52723720),
   (33390608, 739311616), (1114112, 434929680), (1553104928, 968589312), (633044992, 1697185824),
   (3348381760, 1909161984), (1238073344, 2724184128), (7407665280, 2883829760), (11272437760, 376160384),
   (3433267456, 10664443904), (1202094080, 7097090304), (3115844096, 13870104576), (515440640, 11391795712),
   (25772131328, 15909011456), (15036596224, 28662023168), (2616461312, 2871738368), (2938847232, 350177280),
   (18134765568, 17551147008), (17685364736, 1053544448), (7822876672, 34026586112), (29530292224, 26212507648)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 1), (1, 3), (9, 0),
   (0, 9), (62, 23), (123, 43), (201, 116),
   (116, 189), (1289, 440)]

def vs : List (Nat × Nat) :=
  [(0, 1), (1, 4), (5, 1), (5, 17),
   (20, 5), (23, 41), (43, 80), (3, 326),
   (325, 3), (440, 1201)]

/-- Products of generators whose channel parts form 10 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 14 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 14 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (25172780, 2572)

/-- The 28 generators commute pairwise on the 35 qubits. -/
theorem commute (i : Nat) (hi : i < 28) (j : Nat) (hj : j < 28) :
    anti 35 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 14) (ht : t < 2 ^ 14)
    (h : prod gen 14 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 10 anticommuting pairs, so it needs 10 ebits. -/
theorem ebits (k : Nat) (hk : k < 10) (l : Nat) (hl : l < 10) :
    anti 25 (U k) (V l) = decide (k = l) ∧ anti 25 (U k) (U l) = false ∧
    anti 25 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 9 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 25) (h2 : e.2 < 2 ^ 25) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 28 → anti 35 e (gen i) = false) : 9 ≤ weight 25 e := by
  sorry

/-- An error on exactly 9 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 9. -/
theorem distance_attained : logical.1 < 2 ^ 25 ∧ logical.2 < 2 ^ 25 ∧ weight 25 logical = 9 ∧
    (∀ i, i < 28 → anti 35 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 14 → t < 2 ^ 14 → prod gen 14 s t ≠ logical) := by
  sorry

end EaCodes.C25_7_9_10

/-! ### The code [[25,7,10;12]] -/

namespace EaCodes.C25_7_10_12

def gens : List Pauli :=
  [(43515905, 8847360), (8847360, 35586049), (93356034, 10911744), (145129472, 20316162),
   (64159748, 170196992), (35979264, 100007940), (452132872, 136871936), (203980800, 383483912),
   (647987216, 104202240), (171311104, 749305872), (2134409248, 1022230528), (888012800, 1272348704),
   (3981606976, 1728380928), (6023348224, 240615488), (2613641344, 4616421376), (522780672, 2162163840),
   (14446756096, 5496242176), (20528627712, 2659320064), (13583385088, 24124817408), (502497280, 13829767680),
   (38663521280, 24927043584), (121362481152, 14113965056), (54398584832, 32459980800), (105474424832, 22157232128),
   (5092446208, 65386446848), (63171854336, 88430514176), (82689466368, 19767296000), (38960431104, 16484933632),
   (73513877504, 89874825216), (126247829504, 120144904192)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (0, 2), (12, 3),
   (18, 5), (63, 25), (114, 42), (42, 88),
   (511, 70), (70, 441), (2039, 104), (1951, 2039)]

def vs : List (Nat × Nat) :=
  [(0, 1), (1, 4), (5, 1), (3, 15),
   (5, 23), (25, 38), (15, 129), (252, 37),
   (241, 573), (819, 183), (4870, 745), (1310, 4487)]

/-- Products of generators whose channel parts form 12 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 15 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 15 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (27272207, 12583950)

/-- The 30 generators commute pairwise on the 37 qubits. -/
theorem commute (i : Nat) (hi : i < 30) (j : Nat) (hj : j < 30) :
    anti 37 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 15) (ht : t < 2 ^ 15)
    (h : prod gen 15 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 12 anticommuting pairs, so it needs 12 ebits. -/
theorem ebits (k : Nat) (hk : k < 12) (l : Nat) (hl : l < 12) :
    anti 25 (U k) (V l) = decide (k = l) ∧ anti 25 (U k) (U l) = false ∧
    anti 25 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 10 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 25) (h2 : e.2 < 2 ^ 25) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 30 → anti 37 e (gen i) = false) : 10 ≤ weight 25 e := by
  sorry

/-- An error on exactly 10 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 10. -/
theorem distance_attained : logical.1 < 2 ^ 25 ∧ logical.2 < 2 ^ 25 ∧ weight 25 logical = 10 ∧
    (∀ i, i < 30 → anti 37 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 15 → t < 2 ^ 15 → prod gen 15 s t ≠ logical) := by
  sorry

end EaCodes.C25_7_10_12

/-! ### The code [[25,8,9;11]] -/

namespace EaCodes.C25_8_9_11

def gens : List Pauli :=
  [(47153153, 8273920), (8273920, 45203457), (78807042, 33341440), (33341440, 89014274),
   (181452804, 37601280), (37601280, 149749764), (463355912, 21479424), (21479424, 450461704),
   (698023952, 187645952), (1261387776, 45367312), (162316320, 562102272), (25231360, 1747828768),
   (3362996288, 334692352), (6240272384, 461389888), (10245144704, 1297367040), (17940365312, 805093504),
   (1219117312, 2830237696), (1756495872, 8054653184), (2305409536, 23072538624), (4818927616, 11648811520),
   (36072653824, 711344128), (711344128, 36180018176), (36370712576, 8375255040), (859062272, 39810844672),
   (7546671104, 36387143680), (38534627328, 35853357056), (23077478400, 10890969088), (33976418304, 32591929344)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (5, 1), (12, 1),
   (20, 4), (4, 16), (64, 29), (29, 93),
   (180, 55), (55, 131), (1079, 16)]

def vs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 4), (1, 13),
   (37, 1), (36, 37), (293, 20), (305, 293),
   (278, 582), (848, 278), (16, 1063)]

/-- Products of generators whose channel parts form 11 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 14 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 14 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (10491146, 8390538)

/-- The 28 generators commute pairwise on the 36 qubits. -/
theorem commute (i : Nat) (hi : i < 28) (j : Nat) (hj : j < 28) :
    anti 36 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 14) (ht : t < 2 ^ 14)
    (h : prod gen 14 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 11 anticommuting pairs, so it needs 11 ebits. -/
theorem ebits (k : Nat) (hk : k < 11) (l : Nat) (hl : l < 11) :
    anti 25 (U k) (V l) = decide (k = l) ∧ anti 25 (U k) (U l) = false ∧
    anti 25 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 9 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 25) (h2 : e.2 < 2 ^ 25) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 28 → anti 36 e (gen i) = false) : 9 ≤ weight 25 e := by
  sorry

/-- An error on exactly 9 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 9. -/
theorem distance_attained : logical.1 < 2 ^ 25 ∧ logical.2 < 2 ^ 25 ∧ weight 25 logical = 9 ∧
    (∀ i, i < 28 → anti 36 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 14 → t < 2 ^ 14 → prod gen 14 s t ≠ logical) := by
  sorry

end EaCodes.C25_8_9_11
