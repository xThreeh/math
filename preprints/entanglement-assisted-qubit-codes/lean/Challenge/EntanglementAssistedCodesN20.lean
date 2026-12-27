/-!
The entanglement-assisted qubit codes of length 20: the statements, without their proofs.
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

/-! ### The code [[20,4,9;8]] -/

namespace EaCodes.C20_4_9_8

def gens : List Pauli :=
  [(1998849, 671744), (2768896, 311297), (6447106, 626688), (12161024, 782338),
   (323588, 1789952), (1789952, 4169732), (22532104, 163840), (10649600, 17125384),
   (6225936, 9580544), (3289088, 8204304), (61648928, 16883712), (99721216, 856096),
   (3551296, 66068480), (31465472, 128323648), (247296128, 132202496), (53559296, 228339840),
   (110375168, 199421952), (184741888, 261538048), (46465536, 203087872), (207282176, 171958784),
   (184001536, 228122624), (231268352, 58672128), (177129472, 109256704), (71507968, 206432256)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (2, 1), (1, 3),
   (11, 1), (43, 9), (9, 34), (170, 126)]

def vs : List (Nat × Nat) :=
  [(4, 0), (5, 4), (0, 21), (23, 1),
   (1, 10), (86, 27), (77, 86), (126, 212)]

/-- Products of generators whose channel parts form 8 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 12 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 12 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (131393, 789585)

/-- The 24 generators commute pairwise on the 28 qubits. -/
theorem commute (i : Nat) (hi : i < 24) (j : Nat) (hj : j < 24) :
    anti 28 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 12) (ht : t < 2 ^ 12)
    (h : prod gen 12 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 8 anticommuting pairs, so it needs 8 ebits. -/
theorem ebits (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 8) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 9 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 24 → anti 28 e (gen i) = false) : 9 ≤ weight 20 e := by
  sorry

/-- An error on exactly 9 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 9. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 9 ∧
    (∀ i, i < 24 → anti 28 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 12 → t < 2 ^ 12 → prod gen 12 s t ≠ logical) := by
  sorry

end EaCodes.C20_4_9_8

/-! ### The code [[20,5,9;9]] -/

namespace EaCodes.C20_5_9_9

def gens : List Pauli :=
  [(1699841, 946176), (946176, 1540097), (2727938, 1019904), (5214208, 405506),
   (3944452, 5632000), (1437696, 2736132), (8708104, 778240), (17555456, 983048),
   (2449424, 10539008), (14733312, 31830032), (66297888, 28917760), (119095296, 23781408),
   (27209792, 44818432), (36429824, 99930176), (193630336, 40304640), (82247680, 206409856),
   (397394176, 177598464), (240513024, 496644352), (348029440, 421425152), (442396672, 142668288),
   (16184320, 171937792), (186617856, 208233472), (382490624, 75640832), (31600640, 395208704)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (0, 2), (8, 0),
   (0, 8), (38, 24), (62, 38), (243, 29),
   (327, 213)]

def vs : List (Nat × Nat) :=
  [(0, 1), (1, 4), (7, 1), (19, 4),
   (31, 19), (91, 8), (46, 75), (29, 238),
   (213, 402)]

/-- Products of generators whose channel parts form 9 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 12 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 12 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (265904, 527424)

/-- The 24 generators commute pairwise on the 29 qubits. -/
theorem commute (i : Nat) (hi : i < 24) (j : Nat) (hj : j < 24) :
    anti 29 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 12) (ht : t < 2 ^ 12)
    (h : prod gen 12 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 9 anticommuting pairs, so it needs 9 ebits. -/
theorem ebits (k : Nat) (hk : k < 9) (l : Nat) (hl : l < 9) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 9 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 24 → anti 29 e (gen i) = false) : 9 ≤ weight 20 e := by
  sorry

/-- An error on exactly 9 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 9. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 9 ∧
    (∀ i, i < 24 → anti 29 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 12 → t < 2 ^ 12 → prod gen 12 s t ≠ logical) := by
  sorry

end EaCodes.C20_5_9_9

/-! ### The code [[20,5,10;11]] -/

namespace EaCodes.C20_5_10_11

def gens : List Pauli :=
  [(1531905, 638976), (3784704, 958465), (655362, 1753088), (1753088, 2146306),
   (5537796, 4136960), (9379840, 1810436), (1556488, 5914624), (6963200, 15564808),
   (25796624, 1048576), (47185920, 2727952), (12263456, 22511616), (12025856, 65839136),
   (111976512, 39960576), (61980672, 100491328), (231407744, 121946112), (100974592, 181387392),
   (507044096, 195403776), (193306624, 377307392), (575029760, 249487360), (1331617792, 229155328),
   (540001280, 198516736), (1220878336, 178971648), (511232000, 625631232), (669671424, 2076354560),
   (1386737664, 51806208), (1673953280, 304181248)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (1, 1), (6, 2), (2, 4),
   (16, 4), (4, 20), (99, 56), (193, 79),
   (480, 201), (607, 225), (225, 702)]

def vs : List (Nat × Nat) :=
  [(2, 0), (1, 2), (11, 0), (13, 9),
   (43, 5), (46, 43), (56, 91), (79, 142),
   (201, 297), (2392, 247), (3056, 2489)]

/-- Products of generators whose channel parts form 11 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 13 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 13 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (789531, 528473)

/-- The 26 generators commute pairwise on the 31 qubits. -/
theorem commute (i : Nat) (hi : i < 26) (j : Nat) (hj : j < 26) :
    anti 31 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 13) (ht : t < 2 ^ 13)
    (h : prod gen 13 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 11 anticommuting pairs, so it needs 11 ebits. -/
theorem ebits (k : Nat) (hk : k < 11) (l : Nat) (hl : l < 11) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 10 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 26 → anti 31 e (gen i) = false) : 10 ≤ weight 20 e := by
  sorry

/-- An error on exactly 10 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 10. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 10 ∧
    (∀ i, i < 26 → anti 31 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 13 → t < 2 ^ 13 → prod gen 13 s t ≠ logical) := by
  sorry

end EaCodes.C20_5_10_11

/-! ### The code [[20,5,11;13]] -/

namespace EaCodes.C20_5_11_13

def gens : List Pauli :=
  [(1441793, 98304), (98304, 1540097), (3997698, 1097728), (1097728, 2998274),
   (6717444, 2834432), (15417344, 901124), (3358728, 6586368), (2392064, 9945096),
   (17547280, 15892480), (36864000, 7946256), (110673952, 9273344), (256737280, 13975584),
   (14336064, 32194560), (11223040, 57770048), (524304512, 50429952), (700547072, 33669248),
   (41844992, 128172032), (65257472, 182272256), (1158939136, 125026304), (2385756160, 178766336),
   (4812194816, 115179520), (731742208, 4450796544), (89671680, 502202368), (518979584, 930564096),
   (1048219648, 1348403200), (1272905728, 4037382144), (8518606848, 3844636672), (3043524608, 6896951296)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (3, 1), (6, 3), (5, 6),
   (25, 8), (8, 17), (47, 31), (48, 47),
   (132, 109), (109, 233), (819, 14), (14, 829),
   (1500, 86)]

def vs : List (Nat × Nat) :=
  [(0, 1), (1, 2), (11, 3), (3, 8),
   (75, 12), (71, 75), (258, 94), (94, 348),
   (2351, 275), (2232, 2370), (6622, 438), (7003, 6608),
   (86, 1418)]

/-- Products of generators whose channel parts form 13 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 14 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 14 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (525590, 15460)

/-- The 28 generators commute pairwise on the 33 qubits. -/
theorem commute (i : Nat) (hi : i < 28) (j : Nat) (hj : j < 28) :
    anti 33 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 14) (ht : t < 2 ^ 14)
    (h : prod gen 14 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 13 anticommuting pairs, so it needs 13 ebits. -/
theorem ebits (k : Nat) (hk : k < 13) (l : Nat) (hl : l < 13) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 11 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 28 → anti 33 e (gen i) = false) : 11 ≤ weight 20 e := by
  sorry

/-- An error on exactly 11 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 11. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 11 ∧
    (∀ i, i < 28 → anti 33 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 14 → t < 2 ^ 14 → prod gen 14 s t ≠ logical) := by
  sorry

end EaCodes.C20_5_11_13

/-! ### The code [[20,6,7;6]] -/

namespace EaCodes.C20_6_7_6

def gens : List Pauli :=
  [(1431553, 811008), (811008, 1685505), (3923970, 1610752), (7902208, 226306),
   (2030596, 2097152), (2097152, 6224900), (13343752, 6589440), (29658112, 3084296),
   (2297872, 9845760), (16137216, 18164752), (45424672, 33195008), (1737728, 45065248),
   (44945472, 24557568), (9877504, 62613568), (42975360, 31983616), (6817792, 44550272),
   (45816064, 28498944), (5430272, 46777600), (38100480, 25209856), (27307008, 42332672)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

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

/-- The 20 generators commute pairwise on the 26 qubits. -/
theorem commute (i : Nat) (hi : i < 20) (j : Nat) (hj : j < 20) :
    anti 26 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 10) (ht : t < 2 ^ 10)
    (h : prod gen 10 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 6 anticommuting pairs, so it needs 6 ebits. -/
theorem ebits (k : Nat) (hk : k < 6) (l : Nat) (hl : l < 6) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 20 → anti 26 e (gen i) = false) : 7 ≤ weight 20 e := by
  sorry

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 7 ∧
    (∀ i, i < 20 → anti 26 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 10 → t < 2 ^ 10 → prod gen 10 s t ≠ logical) := by
  sorry

end EaCodes.C20_6_7_6

/-! ### The code [[20,6,9;10]] -/

namespace EaCodes.C20_6_9_10

def gens : List Pauli :=
  [(1142785, 397312), (397312, 1531905), (2318338, 983040), (983040, 2908162),
   (5009412, 1277952), (9666560, 2093060), (32948232, 2404352), (6598656, 17985544),
   (950288, 10543104), (2154496, 7233552), (41693216, 31080448), (26886144, 61239328),
   (101621824, 61952000), (53563392, 92270656), (135557248, 65196032), (52613120, 196518016),
   (287555840, 123019264), (655695872, 116842752), (244544000, 583827456), (46956544, 480244224),
   (335422464, 1037656064), (760832000, 782713856), (779601920, 608710656), (881340416, 452982784)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (4, 1), (1, 5),
   (14, 6), (51, 24), (125, 58), (141, 49),
   (298, 113), (113, 347)]

def vs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (2, 18), (16, 2),
   (6, 8), (24, 43), (58, 71), (49, 188),
   (45, 740), (713, 45)]

/-- Products of generators whose channel parts form 10 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 12 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 12 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (526934, 3618)

/-- The 24 generators commute pairwise on the 30 qubits. -/
theorem commute (i : Nat) (hi : i < 24) (j : Nat) (hj : j < 24) :
    anti 30 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 12) (ht : t < 2 ^ 12)
    (h : prod gen 12 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 10 anticommuting pairs, so it needs 10 ebits. -/
theorem ebits (k : Nat) (hk : k < 10) (l : Nat) (hl : l < 10) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 9 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 24 → anti 30 e (gen i) = false) : 9 ≤ weight 20 e := by
  sorry

/-- An error on exactly 9 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 9. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 9 ∧
    (∀ i, i < 24 → anti 30 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 12 → t < 2 ^ 12 → prod gen 12 s t ≠ logical) := by
  sorry

end EaCodes.C20_6_9_10

/-! ### The code [[20,6,10;12]] -/

namespace EaCodes.C20_6_10_12

def gens : List Pauli :=
  [(1310721, 729088), (2826240, 991233), (131074, 1130496), (81920, 3358722),
   (6586372, 1851392), (3948544, 7913476), (8454152, 1196032), (25313280, 3358728),
   (57638928, 3383296), (11771904, 40640528), (8167456, 16130048), (14032896, 19562528),
   (123560000, 28549120), (220438528, 49201216), (532078720, 23191552), (944889856, 64422016),
   (23781632, 131309568), (57909248, 179912960), (1277100544, 44400640), (3399843840, 52068864),
   (200139776, 355311616), (71147520, 735069184), (793372672, 1161412608), (1502199808, 2346723328),
   (482791424, 3614351360), (4207845376, 1805152256)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (6, 1), (10, 0),
   (10, 10), (28, 8), (120, 39), (95, 120),
   (182, 122), (204, 182), (522, 76), (582, 522)]

def vs : List (Nat × Nat) :=
  [(2, 0), (2, 2), (1, 7), (38, 5),
   (15, 35), (8, 20), (302, 63), (63, 273),
   (1382, 100), (100, 1282), (2522, 244), (766, 2402)]

/-- Products of generators whose channel parts form 12 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 13 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 13 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (262353, 5668)

/-- The 26 generators commute pairwise on the 32 qubits. -/
theorem commute (i : Nat) (hi : i < 26) (j : Nat) (hj : j < 26) :
    anti 32 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 13) (ht : t < 2 ^ 13)
    (h : prod gen 13 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 12 anticommuting pairs, so it needs 12 ebits. -/
theorem ebits (k : Nat) (hk : k < 12) (l : Nat) (hl : l < 12) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 10 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 26 → anti 32 e (gen i) = false) : 10 ≤ weight 20 e := by
  sorry

/-- An error on exactly 10 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 10. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 10 ∧
    (∀ i, i < 26 → anti 32 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 13 → t < 2 ^ 13 → prod gen 13 s t ≠ logical) := by
  sorry

end EaCodes.C20_6_10_12

/-! ### The code [[20,8,8;8]] -/

namespace EaCodes.C20_8_8_8

def gens : List Pauli :=
  [(1189889, 994304), (3091456, 852993), (151554, 2657280), (560128, 1760258),
   (4236292, 661504), (9050112, 703492), (3471368, 5357568), (5357568, 16070664),
   (31694864, 8275968), (37636096, 15591440), (9155616, 36227072), (13158400, 18054176),
   (73497664, 6713344), (150368256, 14093376), (25464960, 135459840), (46330880, 70673536),
   (26775808, 34415616), (49095680, 17151232), (100410880, 139052032), (169460736, 80077312)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (0, 1), (4, 0), (0, 4),
   (31, 4), (4, 27), (79, 2), (2, 77)]

def vs : List (Nat × Nat) :=
  [(0, 2), (2, 0), (9, 3), (14, 9),
   (4, 38), (34, 4), (2, 157), (159, 2)]

/-- Products of generators whose channel parts form 8 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 10 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 10 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (524311, 823)

/-- The 20 generators commute pairwise on the 28 qubits. -/
theorem commute (i : Nat) (hi : i < 20) (j : Nat) (hj : j < 20) :
    anti 28 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 10) (ht : t < 2 ^ 10)
    (h : prod gen 10 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 8 anticommuting pairs, so it needs 8 ebits. -/
theorem ebits (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 8) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 8 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 20 → anti 28 e (gen i) = false) : 8 ≤ weight 20 e := by
  sorry

/-- An error on exactly 8 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 8. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 8 ∧
    (∀ i, i < 20 → anti 28 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 10 → t < 2 ^ 10 → prod gen 10 s t ≠ logical) := by
  sorry

end EaCodes.C20_8_8_8

/-! ### The code [[20,10,7;8]] -/

namespace EaCodes.C20_10_7_8

def gens : List Pauli :=
  [(1522689, 948736), (948736, 1656321), (2463746, 1451008), (5645312, 1293314),
   (2574340, 5915136), (1720832, 4000260), (8883720, 6317568), (23094784, 4712456),
   (8236048, 17219072), (2539008, 10162704), (58541088, 17472000), (27957760, 43507232),
   (128015424, 10397696), (215918592, 60814400), (17370752, 115387392), (132164608, 197763712),
   (87369472, 105929216), (194009600, 170228992)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 1), (1, 3), (15, 5),
   (5, 10), (53, 10), (127, 21), (106, 127)]

def vs : List (Nat × Nat) :=
  [(0, 1), (1, 5), (6, 0), (2, 16),
   (18, 2), (10, 63), (138, 32), (95, 191)]

/-- Products of generators whose channel parts form 8 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 9 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 9 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (524501, 101)

/-- The 18 generators commute pairwise on the 28 qubits. -/
theorem commute (i : Nat) (hi : i < 18) (j : Nat) (hj : j < 18) :
    anti 28 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 9) (ht : t < 2 ^ 9)
    (h : prod gen 9 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 8 anticommuting pairs, so it needs 8 ebits. -/
theorem ebits (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 8) :
    anti 20 (U k) (V l) = decide (k = l) ∧ anti 20 (U k) (U l) = false ∧
    anti 20 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 7 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 20) (h2 : e.2 < 2 ^ 20) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 18 → anti 28 e (gen i) = false) : 7 ≤ weight 20 e := by
  sorry

/-- An error on exactly 7 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 7. -/
theorem distance_attained : logical.1 < 2 ^ 20 ∧ logical.2 < 2 ^ 20 ∧ weight 20 logical = 7 ∧
    (∀ i, i < 18 → anti 28 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 9 → t < 2 ^ 9 → prod gen 9 s t ≠ logical) := by
  sorry

end EaCodes.C20_10_7_8
