/-!
The entanglement-assisted qubit codes of length 27: the statements, without their proofs.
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

/-! ### The code [[27,6,13;15]] -/

namespace EaCodes.C27_6_13_15

def gens : List Pauli :=
  [(144179201, 42729472), (311164928, 34865153), (14680066, 381157376), (112721920, 240648194),
   (740818948, 350224384), (1423966208, 147324932), (314572808, 954466304), (954466304, 1914961928),
   (4179886096, 1756102656), (1219231744, 3649568784), (5553782816, 3485728768), (11673010176, 3167485984),
   (21346123840, 1148190720), (1819279360, 19933691968), (494928000, 6531579904), (6665797632, 15046017152),
   (53759443200, 19591856128), (88177115136, 462684416), (42557768192, 82942623744), (6304301056, 46160413184),
   (274441962496, 4211867648), (454243909632, 18606457856), (1098340370432, 90044366848), (1501880647680, 35653683200),
   (1621774307328, 127961399296), (2026336944128, 99762573312), (466013134848, 652188844032), (308188807168, 1693054935040),
   (58167672832, 149946105856), (72770912256, 297869787136), (4254199480320, 757906014208), (804882219008, 4178142593024),
   (876258328576, 4236695306240), (3480646844416, 3802583859200), (1506667528192, 1441523302400), (1807400828928, 1075438288896)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (7, 0), (0, 7),
   (18, 13), (34, 16), (16, 50), (90, 1),
   (324, 74), (74, 270), (1400, 377), (1025, 1400),
   (2881, 1533), (1533, 3772), (59954, 2845)]

def vs : List (Nat × Nat) :=
  [(0, 2), (2, 0), (10, 3), (14, 10),
   (13, 31), (140, 30), (176, 156), (1, 91),
   (144, 660), (832, 218), (16790, 222), (222, 16712),
   (8969, 1107), (10074, 8969), (2845, 57647)]

/-- Products of generators whose channel parts form 15 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 18 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 18 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (67276386, 101350)

/-- The 36 generators commute pairwise on the 42 qubits. -/
theorem commute (i : Nat) (hi : i < 36) (j : Nat) (hj : j < 36) :
    anti 42 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 18) (ht : t < 2 ^ 18)
    (h : prod gen 18 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 15 anticommuting pairs, so it needs 15 ebits. -/
theorem ebits (k : Nat) (hk : k < 15) (l : Nat) (hl : l < 15) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 13 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 36 → anti 42 e (gen i) = false) : 13 ≤ weight 27 e := by
  sorry

/-- An error on exactly 13 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 13. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 13 ∧
    (∀ i, i < 36 → anti 42 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 18 → t < 2 ^ 18 → prod gen 18 s t ≠ logical) := by
  sorry

end EaCodes.C27_6_13_15

/-! ### The code [[27,7,12;14]] -/

namespace EaCodes.C27_7_12_14

def gens : List Pauli :=
  [(228589569, 74842112), (74842112, 165019649), (465174530, 191627264), (191627264, 282460162),
   (734396420, 408813568), (408813568, 865599492), (1534722056, 806092800), (4027318272, 729153544),
   (686817296, 1952186368), (1952186368, 2628517904), (5129764896, 2125725696), (10715660288, 2406875168),
   (1186725952, 9458155520), (4089446400, 5192286272), (17737580672, 2353397760), (36713136128, 3984064640),
   (12179210496, 33381548032), (14054195200, 61476045056), (134475809280, 61131849728), (25698369536, 108261016064),
   (149247230976, 37195612160), (429111377920, 20784612352), (1087137122304, 4804444160), (301157187584, 631363471360),
   (24884809728, 201785999360), (45019693056, 315413893120), (1581400989696, 1014446948352), (825468387328, 1889837522944),
   (632208769024, 92154494976), (74974625792, 616432812032), (291331276800, 558395555840), (693687025664, 554424762368),
   (880795254784, 1447268712448), (1335599562752, 2131990740992)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1), (4, 3), (8, 4),
   (12, 8), (50, 0), (0, 50), (138, 23),
   (23, 157), (648, 394), (1332, 382), (1098, 1332),
   (2907, 1283), (14114, 6694)]

def vs : List (Nat × Nat) :=
  [(0, 1), (1, 2), (3, 7), (23, 6),
   (14, 21), (1, 75), (74, 1), (341, 102),
   (307, 341), (394, 770), (4234, 318), (318, 4532),
   (1283, 3672), (6694, 11524)]

/-- Products of generators whose channel parts form 14 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 17 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 17 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (50382017, 44320)

/-- The 34 generators commute pairwise on the 41 qubits. -/
theorem commute (i : Nat) (hi : i < 34) (j : Nat) (hj : j < 34) :
    anti 41 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 17) (ht : t < 2 ^ 17)
    (h : prod gen 17 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 14 anticommuting pairs, so it needs 14 ebits. -/
theorem ebits (k : Nat) (hk : k < 14) (l : Nat) (hl : l < 14) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 12 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 34 → anti 41 e (gen i) = false) : 12 ≤ weight 27 e := by
  sorry

/-- An error on exactly 12 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 12. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 12 ∧
    (∀ i, i < 34 → anti 41 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 17 → t < 2 ^ 17 → prod gen 17 s t ≠ logical) := by
  sorry

end EaCodes.C27_7_12_14

/-! ### The code [[27,7,13;16]] -/

namespace EaCodes.C27_7_13_16

def gens : List Pauli :=
  [(186384385, 3407872), (3407872, 187170817), (284426242, 163840000), (700710912, 154140674),
   (149684228, 542638080), (5767168, 414449668), (1923874824, 505413632), (505413632, 2089549832),
   (3951820816, 566231040), (7277117440, 1514930192), (11200364576, 288882688), (6999769088, 9573498912),
   (31488999488, 10284695552), (12432179200, 17479761984), (619708544, 3801088000), (4069523456, 5744099456),
   (50305433856, 3765960704), (110871707648, 14328267008), (241267638784, 19465502720), (363868192768, 21551383040),
   (17701536768, 61547741184), (27456438272, 79382447104), (971961796608, 122962837504), (1806053146624, 65973782528),
   (1408737742848, 12251824128), (978619465728, 22365343744), (544165601280, 551073349632), (763942666240, 1126560964608),
   (6695436288, 303173730304), (32322355200, 168468692992), (4052489109504, 1967015591936), (5329169678336, 785448992768),
   (3551356583936, 6439183843328), (1454605860864, 2928632725504), (6084859396096, 3134363533312), (6151846494208, 7871790186496)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 1), (1, 3), (11, 6),
   (30, 5), (27, 30), (61, 1), (109, 41),
   (442, 27), (417, 442), (688, 489), (489, 857),
   (4056, 1725), (2405, 4056), (61055, 11694), (11694, 50129)]

def vs : List (Nat × Nat) :=
  [(0, 1), (0, 5), (5, 0), (6, 13),
   (130, 14), (16, 137), (1, 60), (41, 68),
   (1088, 88), (88, 1048), (104, 16582), (16558, 104),
   (8969, 818), (3306, 9862), (11966, 85530), (102107, 784)]

/-- Products of generators whose channel parts form 16 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 18 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 18 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (67124104, 222280)

/-- The 36 generators commute pairwise on the 43 qubits. -/
theorem commute (i : Nat) (hi : i < 36) (j : Nat) (hj : j < 36) :
    anti 43 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 18) (ht : t < 2 ^ 18)
    (h : prod gen 18 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 16 anticommuting pairs, so it needs 16 ebits. -/
theorem ebits (k : Nat) (hk : k < 16) (l : Nat) (hl : l < 16) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 13 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 36 → anti 43 e (gen i) = false) : 13 ≤ weight 27 e := by
  sorry

/-- An error on exactly 13 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 13. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 13 ∧
    (∀ i, i < 36 → anti 43 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 18 → t < 2 ^ 18 → prod gen 18 s t ≠ logical) := by
  sorry

end EaCodes.C27_7_13_16

/-! ### The code [[27,8,11;13]] -/

namespace EaCodes.C27_8_11_13

def gens : List Pauli :=
  [(138608641, 7929856), (7929856, 138018817), (492896258, 60096512), (60096512, 519307266),
   (860225540, 247201792), (247201792, 1039794180), (2057961480, 588709888), (588709888, 1505558536),
   (3141533712, 95223808), (95223808, 3203203088), (7942111264, 2016346112), (2016346112, 7001079840),
   (10800595008, 3620470784), (3620470784, 9999745088), (23677042816, 8202747904), (8202747904, 18986500224),
   (56275435776, 4919132160), (4919132160, 52604109056), (133740364288, 57612042240), (57612042240, 78559183360),
   (238575813632, 95313854464), (370191761408, 7467697152), (94254794752, 147313786880), (9874833408, 514298218496),
   (774654332928, 141237944320), (278676897792, 1051169067008), (10591674368, 25684017152), (25684017152, 32442097664),
   (778532896768, 862093377536), (862093377536, 266236084224), (5672239104, 449330675712), (37013815296, 316957622272)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0), (7, 1), (12, 7),
   (21, 1), (61, 9), (83, 29), (166, 36),
   (401, 31), (874, 282), (1684, 914), (914, 1286),
   (7847, 966)]

def vs : List (Nat × Nat) :=
  [(0, 1), (0, 3), (1, 6), (7, 11),
   (1, 20), (9, 52), (29, 78), (36, 130),
   (31, 398), (282, 624), (3062, 372), (2690, 3062),
   (966, 7521)]

/-- Products of generators whose channel parts form 13 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 16 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 16 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (100691856, 67128600)

/-- The 32 generators commute pairwise on the 40 qubits. -/
theorem commute (i : Nat) (hi : i < 32) (j : Nat) (hj : j < 32) :
    anti 40 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 16) (ht : t < 2 ^ 16)
    (h : prod gen 16 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 13 anticommuting pairs, so it needs 13 ebits. -/
theorem ebits (k : Nat) (hk : k < 13) (l : Nat) (hl : l < 13) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 11 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 32 → anti 40 e (gen i) = false) : 11 ≤ weight 27 e := by
  sorry

/-- An error on exactly 11 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 11. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 11 ∧
    (∀ i, i < 32 → anti 40 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 16 → t < 2 ^ 16 → prod gen 16 s t ≠ logical) := by
  sorry

end EaCodes.C27_8_11_13

/-! ### The code [[27,8,12;15]] -/

namespace EaCodes.C27_8_12_15

def gens : List Pauli :=
  [(250085377, 26738688), (26738688, 258998273), (502136834, 14942208), (551813120, 218759170),
   (462946308, 613679104), (76808192, 520880132), (1253048328, 260046848), (2407530496, 87031816),
   (2050228240, 2654601216), (238682112, 1947074576), (5673582624, 509214720), (11783503872, 1014366240),
   (2644901952, 11911823360), (637534208, 6637879360), (33432273024, 345899008), (57254215680, 1009123456),
   (2629697792, 28932046848), (18731499520, 40278032640), (115474432512, 23035117568), (151078830080, 51536462336),
   (501915059200, 61851041792), (618586177536, 25147212800), (1536617613312, 9027977216), (3016578826240, 5361371136),
   (28054654976, 102809600000), (116768243712, 251656015872), (897148264448, 2221973831680), (430167162880, 1150879408128),
   (267445223424, 797156835328), (150764257280, 478867505152), (3976587804672, 466109857792), (1953779154944, 911762685952),
   (387263299584, 2279082426368), (788460339200, 1311463899136)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 0), (0, 3), (9, 1),
   (1, 8), (42, 5), (5, 47), (166, 38),
   (128, 166), (976, 199), (199, 791), (1555, 662),
   (662, 1157), (3599, 436), (436, 4027)]

def vs : List (Nat × Nat) :=
  [(0, 1), (0, 5), (6, 0), (7, 21),
   (27, 6), (27, 68), (95, 27), (321, 17),
   (183, 374), (4540, 93), (4657, 4475), (4968, 21359),
   (16391, 4968), (1691, 8347), (9728, 1691)]

/-- Products of generators whose channel parts form 15 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 17 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 17 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (16890447, 78345)

/-- The 34 generators commute pairwise on the 42 qubits. -/
theorem commute (i : Nat) (hi : i < 34) (j : Nat) (hj : j < 34) :
    anti 42 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 17) (ht : t < 2 ^ 17)
    (h : prod gen 17 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 15 anticommuting pairs, so it needs 15 ebits. -/
theorem ebits (k : Nat) (hk : k < 15) (l : Nat) (hl : l < 15) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 12 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 34 → anti 42 e (gen i) = false) : 12 ≤ weight 27 e := by
  sorry

/-- An error on exactly 12 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 12. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 12 ∧
    (∀ i, i < 34 → anti 42 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 17 → t < 2 ^ 17 → prod gen 17 s t ≠ logical) := by
  sorry

end EaCodes.C27_8_12_15

/-! ### The code [[27,8,13;17]] -/

namespace EaCodes.C27_8_13_17

def gens : List Pauli :=
  [(209977345, 17563648), (285999104, 92798977), (247201794, 285736960), (17301504, 263454722),
   (910163972, 140771328), (274989056, 1042546692), (1767899144, 547880960), (816316416, 1103626248),
   (3635413008, 1652817920), (6082002944, 573833232), (3889430560, 4766826496), (471859200, 4092854304),
   (10806100032, 3435134976), (24909971456, 7933001792), (6326321280, 23021486080), (3559915520, 11628970112),
   (51269337344, 19470483456), (17591435264, 51529908480), (125624386048, 13053722624), (27951890432, 132034331136),
   (217437701120, 23120576512), (293703516160, 80569697280), (12138317824, 378381795328), (124576071680, 241907533824),
   (587775610880, 458605199360), (1141639217152, 307176673280), (2263237795840, 92157247488), (79138127872, 2313082904576),
   (480994148352, 1106235097088), (150739091456, 590251573248), (6367150112768, 3888024387584), (16412551675904, 3301351915520),
   (2576963141632, 5577554264064), (490299719680, 11578273234944), (14202550747136, 9348567007232), (10057505046528, 14885886492672)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (4, 3), (14, 4),
   (24, 8), (8, 16), (89, 44), (44, 117),
   (498, 14), (1009, 192), (1847, 244), (244, 1987),
   (7061, 2557), (2557, 4712), (8661, 891), (53578, 31055),
   (43013, 53578)]

def vs : List (Nat × Nat) :=
  [(0, 2), (3, 0), (3, 7), (4, 10),
   (5, 44), (49, 13), (19, 166), (181, 19),
   (14, 508), (192, 817), (750, 2668), (2178, 750),
   (1887, 16695), (18024, 1887), (891, 8878), (91139, 220),
   (220, 91359)]

/-- Products of generators whose channel parts form 17 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 18 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 18 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (84090924, 2275)

/-- The 36 generators commute pairwise on the 44 qubits. -/
theorem commute (i : Nat) (hi : i < 36) (j : Nat) (hj : j < 36) :
    anti 44 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 18) (ht : t < 2 ^ 18)
    (h : prod gen 18 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 17 anticommuting pairs, so it needs 17 ebits. -/
theorem ebits (k : Nat) (hk : k < 17) (l : Nat) (hl : l < 17) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 13 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 36 → anti 44 e (gen i) = false) : 13 ≤ weight 27 e := by
  sorry

/-- An error on exactly 13 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 13. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 13 ∧
    (∀ i, i < 36 → anti 44 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 18 → t < 2 ^ 18 → prod gen 18 s t ≠ logical) := by
  sorry

end EaCodes.C27_8_13_17

/-! ### The code [[27,9,12;16]] -/

namespace EaCodes.C27_9_12_16

def gens : List Pauli :=
  [(225837057, 56360960), (459014144, 103415809), (67764226, 158859264), (24641536, 359792642),
   (656539652, 351797248), (1157103616, 467271684), (3025010696, 255328256), (7771521024, 326500360),
   (327155728, 661520384), (258867200, 1693319184), (871497760, 2658926592), (1316749312, 4522377248),
   (10713563200, 659030016), (18107334656, 1641807936), (742523008, 11522146304), (10179969024, 31986024576),
   (52083294464, 32997638144), (104267251712, 21319123200), (176090251776, 28721020928), (548546281472, 23356244480),
   (26227639296, 39151075328), (8952086528, 75411227648), (56936761344, 222159831040), (261485625344, 407626582016),
   (761726767104, 459026333696), (46977908736, 787093524480), (1909378392064, 570795884544), (1046329294848, 1113499901952),
   (2688462766080, 1309786767360), (5949290971136, 1483269357568), (1870747435008, 3894257778688), (2126207647744, 6697915940864),
   (711856029696, 7662676475904), (581214928896, 4570095878144)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (1, 1), (4, 2), (2, 6),
   (15, 3), (12, 15), (87, 4), (4, 83),
   (352, 192), (416, 352), (776, 113), (889, 776),
   (6251, 2197), (13310, 6478), (20819, 10255), (10255, 31068)]

def vs : List (Nat × Nat) :=
  [(2, 0), (0, 2), (17, 1), (16, 17),
   (39, 1), (1, 38), (177, 2), (228, 181),
   (1104, 114), (114, 1058), (2460, 1182), (1942, 3443),
   (2197, 4350), (6478, 10928), (48228, 11007), (38555, 48228)]

/-- Products of generators whose channel parts form 16 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 17 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 17 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (16779154, 67153044)

/-- The 34 generators commute pairwise on the 43 qubits. -/
theorem commute (i : Nat) (hi : i < 34) (j : Nat) (hj : j < 34) :
    anti 43 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 17) (ht : t < 2 ^ 17)
    (h : prod gen 17 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 16 anticommuting pairs, so it needs 16 ebits. -/
theorem ebits (k : Nat) (hk : k < 16) (l : Nat) (hl : l < 16) :
    anti 27 (U k) (V l) = decide (k = l) ∧ anti 27 (U k) (U l) = false ∧
    anti 27 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 12 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 27) (h2 : e.2 < 2 ^ 27) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 34 → anti 43 e (gen i) = false) : 12 ≤ weight 27 e := by
  sorry

/-- An error on exactly 12 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 12. -/
theorem distance_attained : logical.1 < 2 ^ 27 ∧ logical.2 < 2 ^ 27 ∧ weight 27 logical = 12 ∧
    (∀ i, i < 34 → anti 43 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 17 → t < 2 ^ 17 → prod gen 17 s t ≠ logical) := by
  sorry

end EaCodes.C27_9_12_16
