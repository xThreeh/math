/-!
The entanglement-assisted qubit codes of length 30: the statements, without their proofs.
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

/-! ### The code [[30,8,14;18]] -/

namespace EaCodes.C30_8_14_18

def gens : List Pauli :=
  [(1268776961, 427819008), (427819008, 1377828865), (2864709634, 335544320), (4630511616, 1052770306),
   (2816475140, 5182062592), (887095296, 2466250756), (9629073416, 0), (25769803776, 1039138824),
   (56227790864, 5035261952), (80197189632, 3142582288), (3210739744, 13112442880), (227540992, 20181942304),
   (195663233088, 12287213568), (78859206656, 162438053952), (10374611072, 35981885440), (61751689216, 103260618880),
   (329146958080, 35655778304), (117260156928, 379835121920), (590599946752, 255434162176), (180272234496, 777314632192),
   (2063384708096, 667763605504), (2858196926464, 500674069504), (438071986176, 2410166616064), (221880778752, 1412339599360),
   (4505816010752, 1835122294784), (690513510400, 8507562659840), (16862367719424, 5169554128896), (6243295952896, 9814839140352),
   (33847218552832, 10965660729344), (48276041629696, 7905141080064), (33993851437056, 12954523140096), (48237679476736, 6839646322688),
   (22219671535616, 46981596577792), (9497269501952, 32528652107776), (107075189473280, 67979080368128), (227425446264832, 52422195150848),
   (29514927439872, 83984339959808), (52212319387648, 145841419714560), (111665658462208, 104119817732096), (262395805040640, 203600360374272)]

def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (0, 2), (8, 0),
   (8, 8), (30, 10), (10, 20), (112, 5),
   (413, 2), (548, 254), (1803, 672), (672, 1451),
   (4287, 2875), (16375, 5506), (31700, 15275), (15275, 16511),
   (227297, 85557), (145876, 227297)]

def vs : List (Nat × Nat) :=
  [(0, 1), (0, 4), (6, 0), (36, 0),
   (0, 36), (137, 1), (150, 131), (5, 117),
   (2, 415), (254, 730), (251, 2440), (2419, 251),
   (2875, 7044), (5506, 10869), (9094, 77691), (96041, 6189),
   (285609, 7035), (7035, 278738)]

/-- Products of generators whose channel parts form 18 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 20 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2

def V (k : Nat) : Pauli := prod gen 20 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (671899808, 975333)

/-- The 40 generators commute pairwise on the 48 qubits. -/
theorem commute (i : Nat) (hi : i < 40) (j : Nat) (hj : j < 40) :
    anti 48 (gen i) (gen j) = false := by
  sorry

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 20) (ht : t < 2 ^ 20)
    (h : prod gen 20 s t = (0, 0)) : s = 0 ∧ t = 0 := by
  sorry

/-- On the channel qubits the group contains 18 anticommuting pairs, so it needs 18 ebits. -/
theorem ebits (k : Nat) (hk : k < 18) (l : Nat) (hl : l < 18) :
    anti 30 (U k) (V l) = decide (k = l) ∧ anti 30 (U k) (U l) = false ∧
    anti 30 (V k) (V l) = false := by
  sorry

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 14 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 30) (h2 : e.2 < 2 ^ 30) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 40 → anti 48 e (gen i) = false) : 14 ≤ weight 30 e := by
  sorry

/-- An error on exactly 14 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 14. -/
theorem distance_attained : logical.1 < 2 ^ 30 ∧ logical.2 < 2 ^ 30 ∧ weight 30 logical = 14 ∧
    (∀ i, i < 40 → anti 48 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 20 → t < 2 ^ 20 → prod gen 20 s t ≠ logical) := by
  sorry

end EaCodes.C30_8_14_18
