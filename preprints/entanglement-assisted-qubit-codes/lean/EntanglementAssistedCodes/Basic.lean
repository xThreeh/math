/-
Pauli operators as pairs of bit masks (X part, Z part), and a checked search for the smallest
weight of an error on the first `n` qubits that commutes with a list of generators.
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

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => (allBelow k f && f k)

/-- Whether two operators anticommute on the first `n` qubits. -/
def anti (n : Nat) (a b : Pauli) : Bool :=
  par n (fun q => ((a.1.testBit q && b.2.testBit q) ^^ (a.2.testBit q && b.1.testBit q)))

/-- Product, up to phase. -/
def mul (a b : Pauli) : Pauli := (a.1 ^^^ b.1, a.2 ^^^ b.2)

/-- Number of the first `n` qubits on which the operator is not the identity. -/
def weight (n : Nat) (a : Pauli) : Nat := count n (fun q => (a.1.testBit q || a.2.testBit q))

def tail (r : Nat) (a : Pauli) : Pauli := (a.1 >>> r, a.2 >>> r)

def pick (b : Bool) (a : Pauli) : Pauli := bif b then a else (0, 0)

/-- Product of the generators `g (2 l)` for the bits `l` of `s` and `g (2 l + 1)` for those of `t`. -/
def prod (g : Nat → Pauli) : Nat → Nat → Nat → Pauli
  | 0, _, _ => (0, 0)
  | k + 1, s, t =>
    mul (prod g k s t) (mul (pick (s.testBit k) (g (2 * k))) (pick (t.testBit k) (g (2 * k + 1))))

/-- On the first `r` qubits `g (2 i)` is `X` on qubit `i` and `g (2 i + 1)` is `Z` on qubit `i`. -/
def systematicB (r : Nat) (g : Nat → Pauli) : Bool :=
  allBelow r (fun i => allBelow r (fun q =>
    ((g (2 * i)).1.testBit q == decide (q = i)) && ((g (2 * i)).2.testBit q == false) &&
    ((g (2 * i + 1)).1.testBit q == false) && ((g (2 * i + 1)).2.testBit q == decide (q = i))))

/-- `CX j` and `CZ j` hold the head that `X` or `Z` on tail qubit `j` forces, for generators whose
tail parts are `t`. -/
def colsB (r m : Nat) (t CX CZ : Nat → Pauli) : Bool :=
  allBelow m (fun j => allBelow r (fun i =>
    ((CX j).1.testBit i == (t (2 * i + 1)).2.testBit j) &&
    ((CZ j).1.testBit i == (t (2 * i + 1)).1.testBit j) &&
    ((CX j).2.testBit i == (t (2 * i)).2.testBit j) &&
    ((CZ j).2.testBit i == (t (2 * i)).1.testBit j)))

/-- Applies `f` to `n`; the kernel evaluates `n` to a numeral first. -/
def force {α : Sort _} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (k + 1)) n

/-- Weight test for a finished tail of weight `w` that forces the head `(hx, hz)`. -/
def leaf (r D hx hz w : Nat) : Bool :=
  (Nat.beq w 0 || force (hx ||| hz) (fun h => Nat.ble D (w + count r (fun i => h.testBit i))))

/-- Runs over the tails of weight less than `P`, one qubit at a time, and tests that the whole
error has weight at least `D`. -/
def go (r D P : Nat) (CX CZ : Nat → Pauli) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, hx, hz, w => leaf r D hx hz w
  | k + 1, j, hx, hz, w => bif Nat.ble P (w + 1) then leaf r D hx hz w else
      (go r D P CX CZ k (j + 1) hx hz w &&
       force (hx ^^^ (CX j).1) (fun x => force (hz ^^^ (CX j).2) (fun z =>
         go r D P CX CZ k (j + 1) x z (w + 1))) &&
       force (hx ^^^ (CZ j).1) (fun x => force (hz ^^^ (CZ j).2) (fun z =>
         go r D P CX CZ k (j + 1) x z (w + 1))) &&
       force (hx ^^^ (CX j).1 ^^^ (CZ j).1) (fun x => force (hz ^^^ (CX j).2 ^^^ (CZ j).2) (fun z =>
         go r D P CX CZ k (j + 1) x z (w + 1))))

/-- `U k` and `V k` anticommute on the first `n` qubits; every other pair commutes there. -/
def pairsB (n c : Nat) (U V : Nat → Pauli) : Bool :=
  allBelow c (fun k => allBelow c (fun l =>
    (anti n (U k) (V l) == decide (k = l)) && (anti n (U k) (U l) == false) &&
    (anti n (V k) (V l) == false)))

def commuteB (n k : Nat) (g : Nat → Pauli) : Bool :=
  allBelow k (fun i => allBelow k (fun j => anti n (g i) (g j) == false))

def commuteWithB (n k : Nat) (g : Nat → Pauli) (e : Pauli) : Bool :=
  allBelow k (fun i => anti n e (g i) == false)

/-! ### Parities, counts and bounded checks -/

theorem par_step (k : Nat) (f : Nat → Bool) : par (k + 1) f = (par k f ^^ f k) := rfl

theorem par_congr (f g : Nat → Bool) : ∀ k, (∀ l, l < k → f l = g l) → par k f = par k g
  | 0, _ => rfl
  | k + 1, h => by
    rw [par_step, par_step, par_congr f g k (fun l hl => h l (Nat.lt_succ_of_lt hl)),
      h k (Nat.lt_succ_self k)]

theorem par_zero_of (f : Nat → Bool) : ∀ k, (∀ l, l < k → f l = false) → par k f = false
  | 0, _ => rfl
  | k + 1, h => by
    rw [par_step, par_zero_of f k (fun l hl => h l (Nat.lt_succ_of_lt hl)),
      h k (Nat.lt_succ_self k)] <;> rfl

theorem par_single (f : Nat → Bool) (i : Nat) :
    ∀ k, i < k → (∀ l, l < k → l ≠ i → f l = false) → par k f = f i
  | 0, h, _ => absurd h (Nat.not_lt_zero i)
  | k + 1, h, hz => by
    by_cases hik : i = k
    · subst hik
      rw [par_step, par_zero_of f i (fun l hl => hz l (Nat.lt_succ_of_lt hl) (Nat.ne_of_lt hl)),
        Bool.false_xor]
    · have hk : i < k := by omega
      rw [par_step, par_single f i k hk (fun l hl => hz l (Nat.lt_succ_of_lt hl)),
        hz k (Nat.lt_succ_self k) (fun h' => hik h'.symm), Bool.xor_false]

theorem par_add (f : Nat → Bool) (a : Nat) :
    ∀ b, par (a + b) f = (par a f ^^ par b (fun q => f (a + q)))
  | 0 => (Bool.xor_false _).symm
  | b + 1 => by
    show (par (a + b) f ^^ f (a + b)) = (par a f ^^ (par b (fun q => f (a + q)) ^^ f (a + b)))
    rw [par_add f a b, Bool.xor_assoc]

theorem par_extend (f : Nat → Bool) (n : Nat) (c : Nat) (h : ∀ q, q < c → f (n + q) = false) :
    par (n + c) f = par n f := by
  rw [par_add, par_zero_of (fun q => f (n + q)) c h, Bool.xor_false]

theorem count_congr (f g : Nat → Bool) : ∀ k, (∀ l, l < k → f l = g l) → count k f = count k g
  | 0, _ => rfl
  | k + 1, h => by
    show count k f + (bif f k then 1 else 0) = count k g + (bif g k then 1 else 0)
    rw [count_congr f g k (fun l hl => h l (Nat.lt_succ_of_lt hl)), h k (Nat.lt_succ_self k)]

theorem count_add (f : Nat → Bool) (a : Nat) :
    ∀ b, count (a + b) f = count a f + count b (fun q => f (a + q))
  | 0 => rfl
  | b + 1 => by
    show count (a + b) f + (bif f (a + b) then 1 else 0) =
      count a f + (count b (fun q => f (a + q)) + (bif f (a + b) then 1 else 0))
    rw [count_add f a b, Nat.add_assoc]

theorem count_mono (f : Nat → Bool) (a b : Nat) (h : a ≤ b) : count a f ≤ count b f := by
  have hb : b = a + (b - a) := by omega
  rw [hb, count_add]
  exact Nat.le_add_right _ _

theorem count_succ_true (f : Nat → Bool) (k : Nat) (h : f k = true) :
    count (k + 1) f = count k f + 1 := by
  show count k f + (bif f k then 1 else 0) = count k f + 1
  rw [h] <;> rfl

theorem count_succ_false (f : Nat → Bool) (k : Nat) (h : f k = false) :
    count (k + 1) f = count k f := by
  show count k f + (bif f k then 1 else 0) = count k f
  rw [h] <;> rfl

theorem count_eq_zero (f : Nat → Bool) (k : Nat) (h : count k f = 0) (l : Nat) (hl : l < k) :
    f l = false := by
  cases hf : f l with
  | false => rfl
  | true =>
    have h1 := count_mono f (l + 1) k hl
    rw [count_succ_true f l hf] at h1
    omega

theorem allBelow_spec (f : Nat → Bool) : ∀ k, allBelow k f = true → ∀ l, l < k → f l = true
  | 0, _, l, hl => absurd hl (Nat.not_lt_zero l)
  | k + 1, h, l, hl => by
    have h' : (allBelow k f && f k) = true := h
    rw [Bool.and_eq_true] at h'
    by_cases hk : l = k
    · rw [hk]; exact h'.2
    · exact allBelow_spec f k h'.1 l (by omega)

theorem eq_of_xor_false {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  revert h; cases a <;> cases b <;> decide

theorem or_false_split {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  revert h; cases a <;> cases b <;> decide

theorem bit_above {x n q : Nat} (hx : x < 2 ^ n) (hq : n ≤ q) : x.testBit q = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hq))

/-! ### Meaning of the checks -/

theorem sys_spec {r : Nat} {g : Nat → Pauli} (h : systematicB r g = true) (i : Nat) (hi : i < r)
    (q : Nat) (hq : q < r) :
    (g (2 * i)).1.testBit q = decide (q = i) ∧ (g (2 * i)).2.testBit q = false ∧
    (g (2 * i + 1)).1.testBit q = false ∧ (g (2 * i + 1)).2.testBit q = decide (q = i) := by
  have h1 := allBelow_spec _ r (allBelow_spec _ r h i hi) q hq
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

theorem cols_spec {r m : Nat} {t CX CZ : Nat → Pauli} (h : colsB r m t CX CZ = true)
    (j : Nat) (hj : j < m) (i : Nat) (hi : i < r) :
    (CX j).1.testBit i = (t (2 * i + 1)).2.testBit j ∧
    (CZ j).1.testBit i = (t (2 * i + 1)).1.testBit j ∧
    (CX j).2.testBit i = (t (2 * i)).2.testBit j ∧
    (CZ j).2.testBit i = (t (2 * i)).1.testBit j := by
  have h1 := allBelow_spec _ r (allBelow_spec _ m h j hj) i hi
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

theorem commute_of {n k : Nat} {g : Nat → Pauli} (h : commuteB n k g = true)
    (i : Nat) (hi : i < k) (j : Nat) (hj : j < k) : anti n (g i) (g j) = false := by
  have h1 := allBelow_spec _ k (allBelow_spec _ k h i hi) j hj
  simpa only [beq_iff_eq] using h1

theorem commute_with_of {n k : Nat} {g : Nat → Pauli} {e : Pauli}
    (h : commuteWithB n k g e = true) (i : Nat) (hi : i < k) : anti n e (g i) = false := by
  have h1 := allBelow_spec _ k h i hi
  simpa only [beq_iff_eq] using h1

theorem pairs_of {n c : Nat} {U V : Nat → Pauli} (h : pairsB n c U V = true)
    (k : Nat) (hk : k < c) (l : Nat) (hl : l < c) :
    anti n (U k) (V l) = decide (k = l) ∧ anti n (U k) (U l) = false ∧
    anti n (V k) (V l) = false := by
  have h1 := allBelow_spec _ c (allBelow_spec _ c h k hk) l hl
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

/-! ### Splitting an operator into its first `r` qubits and the rest -/

theorem anti_head_even {r : Nat} {g : Nat → Pauli} (hs : systematicB r g = true) (e : Pauli)
    (i : Nat) (hi : i < r) : anti r e (g (2 * i)) = e.2.testBit i := by
  unfold anti
  refine (par_single _ i r hi (fun l hl hne => ?_)).trans ?_
  · have h := sys_spec hs i hi l hl
    simp only [h.1, h.2.1, decide_eq_false hne, Bool.and_false, Bool.false_xor]
  · have h := sys_spec hs i hi i hi
    simp only [h.1, h.2.1, decide_true, Bool.and_false, Bool.and_true, Bool.false_xor]

theorem anti_head_odd {r : Nat} {g : Nat → Pauli} (hs : systematicB r g = true) (e : Pauli)
    (i : Nat) (hi : i < r) : anti r e (g (2 * i + 1)) = e.1.testBit i := by
  unfold anti
  refine (par_single _ i r hi (fun l hl hne => ?_)).trans ?_
  · have h := sys_spec hs i hi l hl
    simp only [h.2.2.1, h.2.2.2, decide_eq_false hne, Bool.and_false, Bool.false_xor]
  · have h := sys_spec hs i hi i hi
    simp only [h.2.2.1, h.2.2.2, decide_true, Bool.and_false, Bool.and_true, Bool.xor_false]

theorem alice_only (n c : Nat) (e b : Pauli) (h1 : e.1 < 2 ^ n) (h2 : e.2 < 2 ^ n) :
    anti (n + c) e b = anti n e b := by
  unfold anti
  refine par_extend _ n c (fun q _ => ?_)
  simp only [bit_above h1 (Nat.le_add_right n q), bit_above h2 (Nat.le_add_right n q),
    Bool.false_and, Bool.false_xor]

theorem anti_split (r m : Nat) (a b : Pauli) :
    anti (r + m) a b = (anti r a b ^^ anti m (tail r a) (tail r b)) := by
  unfold anti tail
  rw [par_add]
  simp only [Nat.testBit_shiftRight]

theorem weight_split (r m : Nat) (e : Pauli) :
    weight (r + m) e = count r (fun i => (e.1.testBit i || e.2.testBit i)) +
      count m (fun l => ((e.1 >>> r).testBit l || (e.2 >>> r).testBit l)) := by
  unfold weight
  rw [count_add]
  simp only [Nat.testBit_shiftRight]

theorem zero_of_bits (x r m : Nat) (hx : x < 2 ^ (r + m)) (hh : ∀ i, i < r → x.testBit i = false)
    (ht : ∀ l, l < m → (x >>> r).testBit l = false) : x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [Nat.zero_testBit]
  by_cases h1 : q < r
  · exact hh q h1
  · by_cases h2 : q < r + m
    · have h3 := ht (q - r) (by omega)
      rw [Nat.testBit_shiftRight] at h3
      have h4 : r + (q - r) = q := by omega
      rw [h4] at h3
      exact h3
    · exact bit_above hx (by omega)

/-! ### Products of generators -/

theorem pick_fst (b : Bool) (a : Pauli) (q : Nat) :
    (pick b a).1.testBit q = (b && a.1.testBit q) := by
  cases b
  · exact Nat.zero_testBit q
  · rfl

theorem pick_snd (b : Bool) (a : Pauli) (q : Nat) :
    (pick b a).2.testBit q = (b && a.2.testBit q) := by
  cases b
  · exact Nat.zero_testBit q
  · rfl

theorem prod_fst (g : Nat → Pauli) (s t q : Nat) : ∀ k, (prod g k s t).1.testBit q =
    par k (fun l => ((s.testBit l && (g (2 * l)).1.testBit q) ^^
      (t.testBit l && (g (2 * l + 1)).1.testBit q)))
  | 0 => Nat.zero_testBit q
  | k + 1 => by
    show ((prod g k s t).1 ^^^ ((pick (s.testBit k) (g (2 * k))).1 ^^^
      (pick (t.testBit k) (g (2 * k + 1))).1)).testBit q = _
    rw [Nat.testBit_xor, Nat.testBit_xor, prod_fst g s t q k, pick_fst, pick_fst] <;> rfl

theorem prod_snd (g : Nat → Pauli) (s t q : Nat) : ∀ k, (prod g k s t).2.testBit q =
    par k (fun l => ((s.testBit l && (g (2 * l)).2.testBit q) ^^
      (t.testBit l && (g (2 * l + 1)).2.testBit q)))
  | 0 => Nat.zero_testBit q
  | k + 1 => by
    show ((prod g k s t).2 ^^^ ((pick (s.testBit k) (g (2 * k))).2 ^^^
      (pick (t.testBit k) (g (2 * k + 1))).2)).testBit q = _
    rw [Nat.testBit_xor, Nat.testBit_xor, prod_snd g s t q k, pick_snd, pick_snd] <;> rfl

theorem prod_head {r : Nat} {g : Nat → Pauli} (hs : systematicB r g = true) (s t q : Nat)
    (hq : q < r) :
    (prod g r s t).1.testBit q = s.testBit q ∧ (prod g r s t).2.testBit q = t.testBit q := by
  constructor
  · rw [prod_fst]
    refine (par_single _ q r hq (fun l hl hne => ?_)).trans ?_
    · have h := sys_spec hs l hl q hq
      simp only [h.1, h.2.2.1, decide_eq_false (fun h' : q = l => hne h'.symm), Bool.and_false,
        Bool.false_xor]
    · have h := sys_spec hs q hq q hq
      simp only [h.1, h.2.2.1, decide_true, Bool.and_false, Bool.and_true, Bool.xor_false]
  · rw [prod_snd]
    refine (par_single _ q r hq (fun l hl hne => ?_)).trans ?_
    · have h := sys_spec hs l hl q hq
      simp only [h.2.1, h.2.2.2, decide_eq_false (fun h' : q = l => hne h'.symm), Bool.and_false,
        Bool.false_xor]
    · have h := sys_spec hs q hq q hq
      simp only [h.2.1, h.2.2.2, decide_true, Bool.and_false, Bool.and_true, Bool.false_xor]

/-- The generators are independent: only the empty product is the identity. -/
theorem independent_of {r : Nat} {g : Nat → Pauli} (hs : systematicB r g = true) (s t : Nat)
    (hs' : s < 2 ^ r) (ht' : t < 2 ^ r) (h : prod g r s t = (0, 0)) : s = 0 ∧ t = 0 := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro q
    by_cases hq : q < r
    · have h1 := (prod_head hs s t q hq).1
      rw [h] at h1
      exact h1.symm
    · rw [Nat.zero_testBit]; exact bit_above hs' (by omega)
  · apply Nat.eq_of_testBit_eq
    intro q
    by_cases hq : q < r
    · have h1 := (prod_head hs s t q hq).2
      rw [h] at h1
      exact h1.symm
    · rw [Nat.zero_testBit]; exact bit_above ht' (by omega)

/-- Only one product can equal `e`; if that one differs, `e` is not a product of generators. -/
theorem outside_of {r : Nat} {g : Nat → Pauli} (hs : systematicB r g = true) {e : Pauli}
    (h : decide (prod g r (e.1 % 2 ^ r) (e.2 % 2 ^ r) ≠ e) = true) (s t : Nat)
    (hs' : s < 2 ^ r) (ht' : t < 2 ^ r) : prod g r s t ≠ e := by
  intro he
  have h1 : s = e.1 % 2 ^ r := by
    apply Nat.eq_of_testBit_eq
    intro q
    rw [Nat.testBit_mod_two_pow]
    by_cases hq : q < r
    · rw [decide_eq_true hq, Bool.true_and, ← (prod_head hs s t q hq).1, he]
    · rw [decide_eq_false hq, Bool.false_and]; exact bit_above hs' (by omega)
  have h2 : t = e.2 % 2 ^ r := by
    apply Nat.eq_of_testBit_eq
    intro q
    rw [Nat.testBit_mod_two_pow]
    by_cases hq : q < r
    · rw [decide_eq_true hq, Bool.true_and, ← (prod_head hs s t q hq).2, he]
    · rw [decide_eq_false hq, Bool.false_and]; exact bit_above ht' (by omega)
  exact of_decide_eq_true h (by rw [← h1, ← h2]; exact he)

/-! ### The search proves the distance -/

theorem force_eq {α : Sort _} (n : Nat) (f : Nat → α) : force n f = f n := by
  cases n <;> rfl

theorem count_le (f : Nat → Bool) : ∀ k, count k f ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have h := count_le f k
    cases hf : f k with
    | true => rw [count_succ_true f k hf]; omega
    | false => rw [count_succ_false f k hf]; omega

theorem leaf_spec {r D hx hz w : Nat} (h : leaf r D hx hz w = true) :
    w = 0 ∨ D ≤ w + count r (fun i => (hx ||| hz).testBit i) := by
  unfold leaf at h
  rw [force_eq, Bool.or_eq_true] at h
  cases h with
  | inl h => exact Or.inl (Nat.eq_of_beq_eq_true h)
  | inr h => exact Or.inr (Nat.le_of_ble_eq_true h)

/-- If the count does not grow after `j`, everything after `j` is false. -/
theorem rest_false (f : Nat → Bool) (j m : Nat) (h : count m f ≤ count j f) (l : Nat)
    (hj : j ≤ l) (hl : l < m) : f l = false := by
  cases hf : f l with
  | false => rfl
  | true =>
    have h1 := count_mono f j l hj
    have h2 := count_mono f (l + 1) m hl
    rw [count_succ_true f l hf] at h2
    omega

theorem par_rest (f : Nat → Bool) (j m : Nat) (hjm : j ≤ m)
    (h : ∀ l, j ≤ l → l < m → f l = false) : par m f = par j f := by
  have hm : m = j + (m - j) := by omega
  rw [hm]
  exact par_extend f j (m - j) (fun q hq => h (j + q) (by omega) (by omega))

theorem leaf_sound (r D P m j : Nat) (A B A' B' : Nat → Nat → Bool) (α β X Z : Nat → Bool)
    (hX : ∀ i, i < r → par m (fun l => ((α l && A i l) ^^ (β l && B i l))) = X i)
    (hZ : ∀ i, i < r → par m (fun l => ((α l && A' i l) ^^ (β l && B' i l))) = Z i)
    (hx hz w : Nat) (hjm : j ≤ m) (hP : j = m ∨ P ≤ w + 1) (hl : leaf r D hx hz w = true)
    (hhx : ∀ i, i < r → hx.testBit i = par j (fun l => ((α l && A i l) ^^ (β l && B i l))))
    (hhz : ∀ i, i < r → hz.testBit i = par j (fun l => ((α l && A' i l) ^^ (β l && B' i l))))
    (hw : w = count j (fun l => (α l || β l))) :
    P ≤ count m (fun l => (α l || β l)) ∨ count m (fun l => (α l || β l)) = 0 ∨
      D ≤ count m (fun l => (α l || β l)) + count r (fun i => (X i || Z i)) := by
  have hmono := count_mono (fun l => (α l || β l)) j m hjm
  by_cases hle : count m (fun l => (α l || β l)) ≤ count j (fun l => (α l || β l))
  · right
    have hoff : ∀ l, j ≤ l → l < m → α l = false ∧ β l = false := fun l h1 h2 =>
      or_false_split (rest_false (fun l => (α l || β l)) j m hle l h1 h2)
    have hcm : count m (fun l => (α l || β l)) = w := by omega
    rw [hcm]
    cases leaf_spec hl with
    | inl h => exact Or.inl h
    | inr h =>
      right
      have hcc : count r (fun i => (hx ||| hz).testBit i) = count r (fun i => (X i || Z i)) :=
        count_congr _ _ r (fun i hi => by
          have h1 : hx.testBit i = X i := by
            rw [hhx i hi, ← hX i hi]
            exact (par_rest _ j m hjm (fun l h1 h2 => by
              simp only [(hoff l h1 h2).1, (hoff l h1 h2).2, Bool.false_and, Bool.false_xor])).symm
          have h2 : hz.testBit i = Z i := by
            rw [hhz i hi, ← hZ i hi]
            exact (par_rest _ j m hjm (fun l h1 h2 => by
              simp only [(hoff l h1 h2).1, (hoff l h1 h2).2, Bool.false_and, Bool.false_xor])).symm
          show (hx ||| hz).testBit i = (X i || Z i)
          rw [Nat.testBit_or, h1, h2])
      rw [← hcc]
      exact h
  · left
    cases hP with
    | inl h => subst h; omega
    | inr h => omega

theorem go_sound (r D P m : Nat) (CX CZ : Nat → Pauli) (A B A' B' : Nat → Nat → Bool)
    (α β X Z : Nat → Bool)
    (hC : ∀ j, j < m → ∀ i, i < r → (CX j).1.testBit i = A i j ∧ (CZ j).1.testBit i = B i j ∧
      (CX j).2.testBit i = A' i j ∧ (CZ j).2.testBit i = B' i j)
    (hX : ∀ i, i < r → par m (fun l => ((α l && A i l) ^^ (β l && B i l))) = X i)
    (hZ : ∀ i, i < r → par m (fun l => ((α l && A' i l) ^^ (β l && B' i l))) = Z i) :
    ∀ k j hx hz w, go r D P CX CZ k j hx hz w = true → j + k = m →
      (∀ i, i < r → hx.testBit i = par j (fun l => ((α l && A i l) ^^ (β l && B i l)))) →
      (∀ i, i < r → hz.testBit i = par j (fun l => ((α l && A' i l) ^^ (β l && B' i l)))) →
      w = count j (fun l => (α l || β l)) →
      P ≤ count m (fun l => (α l || β l)) ∨ count m (fun l => (α l || β l)) = 0 ∨
        D ≤ count m (fun l => (α l || β l)) + count r (fun i => (X i || Z i)) := by
  intro k
  induction k with
  | zero =>
    intro j hx hz w hgo hjm hhx hhz hw
    exact leaf_sound r D P m j A B A' B' α β X Z hX hZ hx hz w (by omega) (Or.inl (by omega)) hgo
      hhx hhz hw
  | succ k ih =>
    intro j hx hz w hgo hjm hhx hhz hw
    have hjlt : j < m := by omega
    have hjm' : j + 1 + k = m := by omega
    have hc := hC j hjlt
    unfold go at hgo
    cases hb : Nat.ble P (w + 1) with
    | true =>
      rw [hb] at hgo
      exact leaf_sound r D P m j A B A' B' α β X Z hX hZ hx hz w (Nat.le_of_lt hjlt)
        (Or.inr (Nat.le_of_ble_eq_true hb)) hgo hhx hhz hw
    | false =>
      rw [hb, cond_false] at hgo
      simp only [force_eq, Bool.and_eq_true] at hgo
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hgo
      cases ha : α j <;> cases hb : β j
      · refine ih (j + 1) _ _ _ h1 hjm' (fun i hi => ?_) (fun i hi => ?_) ?_
        · simp only [hhx i hi, par_step, ha, hb, Bool.false_and, Bool.xor_false]
        · simp only [hhz i hi, par_step, ha, hb, Bool.false_and, Bool.xor_false]
        · rw [count_succ_false (fun l => (α l || β l)) j (by simp only [ha, hb, Bool.or_false])]
          exact hw
      · refine ih (j + 1) _ _ _ h3 hjm' (fun i hi => ?_) (fun i hi => ?_) ?_
        · simp only [Nat.testBit_xor, hhx i hi, (hc i hi).2.1, par_step, ha, hb, Bool.false_and,
            Bool.true_and, Bool.false_xor]
        · simp only [Nat.testBit_xor, hhz i hi, (hc i hi).2.2.2, par_step, ha, hb, Bool.false_and,
            Bool.true_and, Bool.false_xor]
        · rw [count_succ_true (fun l => (α l || β l)) j (by simp only [ha, hb, Bool.false_or]), hw]
      · refine ih (j + 1) _ _ _ h2 hjm' (fun i hi => ?_) (fun i hi => ?_) ?_
        · simp only [Nat.testBit_xor, hhx i hi, (hc i hi).1, par_step, ha, hb, Bool.false_and,
            Bool.true_and, Bool.xor_false]
        · simp only [Nat.testBit_xor, hhz i hi, (hc i hi).2.2.1, par_step, ha, hb, Bool.false_and,
            Bool.true_and, Bool.xor_false]
        · rw [count_succ_true (fun l => (α l || β l)) j (by simp only [ha, hb, Bool.or_false]), hw]
      · refine ih (j + 1) _ _ _ h4 hjm' (fun i hi => ?_) (fun i hi => ?_) ?_
        · simp only [Nat.testBit_xor, hhx i hi, (hc i hi).1, (hc i hi).2.1, par_step, ha, hb,
            Bool.true_and, Bool.xor_assoc]
        · simp only [Nat.testBit_xor, hhz i hi, (hc i hi).2.2.1, (hc i hi).2.2.2, par_step, ha, hb,
            Bool.true_and, Bool.xor_assoc]
        · rw [count_succ_true (fun l => (α l || β l)) j (by simp only [ha, hb, Bool.or_true]), hw]

/-- One view of the code: `h` is an operator on `r` head qubits, `t` its part on `m` tail qubits,
and `gh i`, `gt i` are the parts of generator `i` there. If the operator commutes with all of them
and the search succeeds, then its tail has weight at least `P`, or it is the identity on the tail,
or its total weight is at least `D`. -/
theorem view (r m D P : Nat) (gh gt CX CZ : Nat → Pauli) (h t : Pauli)
    (hsys : systematicB r gh = true) (hcols : colsB r m gt CX CZ = true)
    (hgo : go r D P CX CZ m 0 0 0 0 = true)
    (hcomm : ∀ i, i < 2 * r → (anti r h (gh i) ^^ anti m t (gt i)) = false) :
    P ≤ weight m t ∨ (weight m t = 0 ∧ ∀ i, i < r → h.1.testBit i = false ∧ h.2.testBit i = false) ∨
      D ≤ weight m t + weight r h := by
  have hx : ∀ i, i < r → anti m t (gt (2 * i + 1)) = h.1.testBit i := by
    intro i hi
    have h1 := hcomm (2 * i + 1) (by omega)
    rw [anti_head_odd hsys h i hi] at h1
    exact (eq_of_xor_false h1).symm
  have hz : ∀ i, i < r → anti m t (gt (2 * i)) = h.2.testBit i := by
    intro i hi
    have h1 := hcomm (2 * i) (by omega)
    rw [anti_head_even hsys h i hi] at h1
    exact (eq_of_xor_false h1).symm
  have key := go_sound r D P m CX CZ
    (fun i l => (gt (2 * i + 1)).2.testBit l) (fun i l => (gt (2 * i + 1)).1.testBit l)
    (fun i l => (gt (2 * i)).2.testBit l) (fun i l => (gt (2 * i)).1.testBit l)
    (fun l => t.1.testBit l) (fun l => t.2.testBit l)
    (fun i => h.1.testBit i) (fun i => h.2.testBit i)
    (fun j hj i hi => cols_spec hcols j hj i hi) hx hz m 0 0 0 0 hgo (Nat.zero_add m)
    (fun i _ => Nat.zero_testBit i) (fun i _ => Nat.zero_testBit i) rfl
  cases key with
  | inl h1 => exact Or.inl h1
  | inr key =>
    cases key with
    | inr h1 => exact Or.inr (Or.inr h1)
    | inl h0 =>
      refine Or.inr (Or.inl ⟨h0, fun i hi => ?_⟩)
      have ht : ∀ l, l < m → t.1.testBit l = false ∧ t.2.testBit l = false :=
        fun l hl => or_false_split (count_eq_zero _ m h0 l hl)
      constructor
      · rw [← hx i hi]
        exact par_zero_of _ m (fun l hl => by
          simp only [(ht l hl).1, (ht l hl).2, Bool.false_and, Bool.false_xor])
      · rw [← hz i hi]
        exact par_zero_of _ m (fun l hl => by
          simp only [(ht l hl).1, (ht l hl).2, Bool.false_and, Bool.false_xor])

/-! ### Products of generators commute with what the generators commute with -/

theorem par_xor (f g : Nat → Bool) : ∀ k, par k (fun l => (f l ^^ g l)) = (par k f ^^ par k g)
  | 0 => rfl
  | k + 1 => by
    rw [par_step, par_step, par_step, par_xor f g k]
    cases par k f <;> cases par k g <;> cases f k <;> cases g k <;> rfl

theorem anti_mul (n : Nat) (e a b : Pauli) : anti n e (mul a b) = (anti n e a ^^ anti n e b) := by
  unfold anti
  rw [← par_xor]
  refine par_congr _ _ n (fun q _ => ?_)
  show ((e.1.testBit q && (a.2 ^^^ b.2).testBit q) ^^ (e.2.testBit q && (a.1 ^^^ b.1).testBit q)) = _
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases e.1.testBit q <;> cases e.2.testBit q <;> cases a.1.testBit q <;> cases a.2.testBit q <;>
    cases b.1.testBit q <;> cases b.2.testBit q <;> rfl

theorem anti_identity (n : Nat) (e : Pauli) : anti n e (0, 0) = false :=
  par_zero_of _ n (fun q _ => by simp only [Nat.zero_testBit, Bool.and_false, Bool.false_xor])

theorem anti_pick (n : Nat) (e a : Pauli) (b : Bool) (h : anti n e a = false) :
    anti n e (pick b a) = false := by
  cases b
  · exact anti_identity n e
  · exact h

theorem anti_prod (n : Nat) (e : Pauli) (g : Nat → Pauli) (s t : Nat) :
    ∀ k, (∀ i, i < 2 * k → anti n e (g i) = false) → anti n e (prod g k s t) = false
  | 0, _ => anti_identity n e
  | k + 1, h => by
    show anti n e (mul (prod g k s t) (mul (pick (s.testBit k) (g (2 * k)))
      (pick (t.testBit k) (g (2 * k + 1))))) = false
    rw [anti_mul, anti_mul, anti_prod n e g s t k (fun i hi => h i (by omega)),
      anti_pick n e _ _ (h (2 * k) (by omega)), anti_pick n e _ _ (h (2 * k + 1) (by omega))]
    rfl

/-- Two views of the same code. In the first one the head is the first `r` qubits; in the second
one, with generators that are products of the first ones, the head is the last `r` qubits. An error
with little weight in both tails is found by the searches, and any other has weight at least `D`. -/
theorem distance_of_check (n c r m D P Q : Nat) (g CX CZ CX' CZ' : Nat → Pauli)
    (ms : Nat → Nat × Nat) (hn : n = r + m) (hD : D + (m - r) ≤ P + Q)
    (hsys : systematicB r g = true) (hcols : colsB r m (fun i => tail r (g i)) CX CZ = true)
    (hgo : go r D P CX CZ m 0 0 0 0 = true)
    (hsys' : systematicB r (fun i => tail m (prod g r (ms i).1 (ms i).2)) = true)
    (hcols' : colsB r m (fun i => prod g r (ms i).1 (ms i).2) CX' CZ' = true)
    (hgo' : go r D Q CX' CZ' m 0 0 0 0 = true)
    (e : Pauli) (he1 : e.1 < 2 ^ n) (he2 : e.2 < 2 ^ n) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 2 * r → anti (n + c) e (g i) = false) : D ≤ weight n e := by
  subst hn
  have hA : ∀ i, i < 2 * r → anti (r + m) e (g i) = false := fun i hi => by
    rw [← alice_only (r + m) c e _ he1 he2]; exact hcomm i hi
  have v1 := view r m D P g (fun i => tail r (g i)) CX CZ e (tail r e) hsys hcols hgo
    (fun i hi => by rw [← anti_split]; exact hA i hi)
  have v2 := view r m D Q (fun i => tail m (prod g r (ms i).1 (ms i).2))
    (fun i => prod g r (ms i).1 (ms i).2) CX' CZ' (tail m e) e hsys' hcols' hgo'
    (fun i _ => by
      have h1 := anti_prod (r + m) e g (ms i).1 (ms i).2 r hA
      rw [Nat.add_comm r m, anti_split] at h1
      rw [Bool.xor_comm]
      exact h1)
  have w1 : weight (r + m) e = weight r e + weight m (tail r e) := weight_split r m e
  have w2 : weight (r + m) e = weight m e + weight r (tail m e) := by
    rw [Nat.add_comm r m]; exact weight_split m r e
  have hzero : (∀ i, i < r → e.1.testBit i = false ∧ e.2.testBit i = false) →
      weight m (tail r e) = 0 → D ≤ weight (r + m) e := by
    intro hh h0
    exfalso
    have ht : ∀ l, l < m → (e.1 >>> r).testBit l = false ∧ (e.2 >>> r).testBit l = false :=
      fun l hl => or_false_split (count_eq_zero _ m h0 l hl)
    have h1 : e.1 = 0 := zero_of_bits e.1 r m he1 (fun i hi => (hh i hi).1) (fun l hl => (ht l hl).1)
    have h2 : e.2 = 0 := zero_of_bits e.2 r m he2 (fun i hi => (hh i hi).2) (fun l hl => (ht l hl).2)
    apply hne
    cases e with
    | mk a b =>
      have h1' : a = 0 := h1
      have h2' : b = 0 := h2
      rw [h1', h2']
  cases v1 with
  | inr v1 =>
    cases v1 with
    | inl h => exact hzero h.2 h.1
    | inr h => omega
  | inl h1 =>
    cases v2 with
    | inr v2 =>
      cases v2 with
      | inr h => omega
      | inl h =>
        -- the second tail and the second head are both zero, so the error is the identity
        have h3 : ∀ q, q < r + m → e.1.testBit q = false ∧ e.2.testBit q = false := by
          intro q hq
          by_cases hqm : q < m
          · exact or_false_split (count_eq_zero _ m h.1 q hqm)
          · have h4 := h.2 (q - m) (by omega)
            have h5 : m + (q - m) = q := by omega
            simp only [tail, Nat.testBit_shiftRight, h5] at h4
            exact h4
        refine hzero (fun i hi => h3 i (by omega)) ?_
        refine Nat.eq_zero_of_not_pos (fun hpos => ?_)
        have h6 : weight m (tail r e) = count m (fun _ => false) :=
          count_congr _ _ m (fun l hl => by
            simp only [tail, Nat.testBit_shiftRight, (h3 (r + l) (by omega)).1,
              (h3 (r + l) (by omega)).2, Bool.or_false])
        have h7 : ∀ k, count k (fun _ => false) = 0 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => rw [count_succ_false _ k rfl]; exact ih
        rw [h6, h7] at hpos
        exact Nat.lt_irrefl 0 hpos
    | inl h2 =>
      have h3 : weight m e ≤ weight r e + (m - r) := by
        by_cases hmr : m ≤ r
        · have h4 : weight m e ≤ weight r e := count_mono _ m r hmr
          omega
        · have h4 : m = r + (m - r) := by omega
          have h5 : weight m e = weight r e + weight (m - r) (tail r e) := by
            have h6 := weight_split r (m - r) e
            rw [← h4] at h6
            exact h6
          have h7 : weight (m - r) (tail r e) ≤ m - r := count_le _ (m - r)
          omega
      omega

end EaCodes
