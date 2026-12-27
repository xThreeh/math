import SquareWithoutZeros.Extension
import SquareWithoutZeros.Program
import Mathlib.Algebra.BigOperators.Intervals

/-! # The program counts the matrices

`card_of_total` proves that `total m` is the number of binary matrices of order `m + 1` whose square has no zero
entry, for `1 ≤ m ≤ 6`, and `values` gives the table of the paper from the values that the program printed. -/

namespace SquareWithoutZeros

open Finset

/-! ## Bits -/

theorem bits_lt (p : ℕ → Bool) (k : ℕ) : bits p k < 2 ^ k := by
  induction k with
  | zero => simp [bits]
  | succ k ih =>
    rw [bits, pow_succ]
    split <;> omega

theorem testBit_bits (p : ℕ → Bool) (k t : ℕ) : (bits p k).testBit t = (decide (t < k) && p t) := by
  induction k with
  | zero => simp [bits]
  | succ k ih =>
    by_cases ht : k + 1 ≤ t
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bits_lt p (k + 1)) (Nat.pow_le_pow_right (by norm_num) ht))]
      simp [show ¬ t < k + 1 by omega]
    · rw [bits]
      have hl := bits_lt p k
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (not_le.1 ht)) with h | rfl
      · have : (bits p k + if p k then 2 ^ k else 0).testBit t = (bits p k).testBit t := by
          split
          · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h]
          · rfl
        rw [this, ih]
        simp [h, show t < k + 1 by omega]
      · split
        · rename_i hp
          rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hl]
          simp [hp]
        · rename_i hp
          rw [Nat.add_zero, Nat.testBit_lt_two_pow hl]
          simp [hp]

theorem anyBelow_eq (p : ℕ → Bool) (k : ℕ) : anyBelow p k = decide (∃ t < k, p t = true) := by
  induction k with
  | zero => simp [anyBelow]
  | succ k ih =>
    rw [anyBelow, ih]
    by_cases h : p k = true
    · simp only [h, Bool.or_true]
      exact (decide_eq_true ⟨k, by omega, h⟩).symm
    · simp only [Bool.eq_false_iff.2 h, Bool.or_false]
      congr 1
      apply propext
      constructor
      · rintro ⟨t, ht, h'⟩; exact ⟨t, by omega, h'⟩
      · rintro ⟨t, ht, h'⟩
        refine ⟨t, ?_, h'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
        · exact ht
        · exact absurd h' h

theorem sumFrom_eq (f : ℕ → ℕ) (a k acc : ℕ) : sumFrom f a k acc = acc + ∑ i ∈ Ico a (a + k), f i := by
  induction k generalizing a acc with
  | zero => simp [sumFrom]
  | succ k ih =>
    rw [sumFrom, ih, show a + 1 + k = a + (k + 1) by omega,
      sum_eq_sum_Ico_succ_bot (show a < a + (k + 1) by omega) f]
    ring

/-! ## Words -/

theorem testBit_allBelow (f : ℕ → UInt64) (k t : ℕ) (ht : t < 64) :
    (allBelow f k).toNat.testBit t = decide (∀ i < k, (f i).toNat.testBit t = true) := by
  induction k with
  | zero =>
    rw [allBelow]
    have : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]
    simp [ht]
  | succ k ih =>
    rw [allBelow, UInt64.toNat_and, Nat.testBit_and, ih]
    by_cases h : (f k).toNat.testBit t = true
    · simp only [h, Bool.and_true]
      congr 1
      apply propext
      constructor
      · intro H i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact H i hi
        · exact h
      · intro H i hi; exact H i (by omega)
    · simp only [Bool.eq_false_iff.2 h, Bool.and_false]
      symm
      rw [decide_eq_false_iff_not]
      intro H
      exact h (H k (by omega))

/-! ## Counting the bits -/

theorem ones_add (x a b : ℕ) : ones x (a + b) = ones x a + ones (x / 2 ^ a) b := by
  induction b with
  | zero => simp [ones]
  | succ b ih =>
    rw [← Nat.add_assoc, ones, ih, ones, Nat.testBit_div_two_pow, Nat.add_comm b a]
    ring

theorem ones_mod (x k : ℕ) : ones (x % 2 ^ k) k = ones x k := by
  suffices ∀ j ≤ k, ones (x % 2 ^ k) j = ones x j from this k le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ones, ones, ih (by omega), Nat.testBit_mod_two_pow]
    simp [show j < k by omega]

theorem ones_eq_card (x k : ℕ) : ones x k = ((range k).filter fun t => x.testBit t = true).card := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ones, ih, range_add_one, filter_insert]
    split
    · rw [card_insert_of_notMem (by simp)]
    · rfl

theorem onesTable_getD {y : ℕ} (hy : y < 65536) : onesTable.getD y 0 = ones y 16 := by
  rw [onesTable, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hy]

theorem pop_eq {T : Array ℕ} (hT : ∀ y < 65536, T.getD y 0 = ones y 16) (x : UInt64) :
    pop T x = ones x.toNat 64 := by
  have hx := x.toNat_lt
  have h16 : ∀ y : UInt64, (y &&& 0xFFFF).toNat = y.toNat % 2 ^ 16 := fun y => by
    rw [UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hs : ∀ k : UInt64, k.toNat < 64 → (x >>> k).toNat = x.toNat / 2 ^ k.toNat := fun k hk => by
    rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
  rw [pop, h16, h16, h16, hs 16 (by decide), hs 32 (by decide), hs 48 (by decide)]
  simp only [show UInt64.toNat 16 = 16 from rfl, show UInt64.toNat 32 = 32 from rfl,
    show UInt64.toNat 48 = 48 from rfl]
  set a := x.toNat
  have h48 : a / 2 ^ 48 < 65536 := Nat.div_lt_of_lt_mul (by omega)
  rw [hT (a % 2 ^ 16) (Nat.mod_lt _ (by norm_num)),
    hT (a / 2 ^ 16 % 2 ^ 16) (Nat.mod_lt _ (by norm_num)),
    hT (a / 2 ^ 32 % 2 ^ 16) (Nat.mod_lt _ (by norm_num)), hT _ h48,
    ones_mod, ones_mod, ones_mod, show (64 : ℕ) = 16 + (16 + (16 + 16)) from rfl, ones_add, ones_add,
    ones_add, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add]
  ring

/-! ## Sets of vertices as numbers -/

/-- The set of the vertices `i < m` with bit `i` of `s`. -/
def toFin (m s : ℕ) : Finset (Fin m) := univ.filter fun i => s.testBit i = true

/-- The number whose bits are the set `c`. -/
def code (m : ℕ) (c : Finset (Fin m)) : ℕ := bits (fun i => decide (∃ h : i < m, (⟨i, h⟩ : Fin m) ∈ c)) m

theorem mem_toFin {m s : ℕ} {i : Fin m} : i ∈ toFin m s ↔ s.testBit i = true := by simp [toFin]

theorem code_lt (m : ℕ) (c : Finset (Fin m)) : code m c < 2 ^ m := bits_lt _ _

theorem toFin_code (m : ℕ) (c : Finset (Fin m)) : toFin m (code m c) = c := by
  ext i
  rw [mem_toFin, code, testBit_bits]
  simp [i.2]

theorem eq_of_testBit {m x y : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (h : ∀ i : Fin m, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact h ⟨i, hi⟩
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem code_toFin {m t : ℕ} (ht : t < 2 ^ m) : code m (toFin m t) = t := by
  apply eq_of_testBit (code_lt _ _) ht
  intro i
  rw [code, testBit_bits]
  simp [i.2, mem_toFin]

theorem eq_zero_iff {m x : ℕ} (hx : x < 2 ^ m) : x = 0 ↔ ∀ i : Fin m, x.testBit i = false := by
  constructor
  · rintro rfl i; simp
  · intro h
    exact eq_of_testBit hx (Nat.two_pow_pos m) fun i => by simp [h i]

theorem and_ne_zero {m s t : ℕ} (hs : s < 2 ^ m) :
    (s &&& t != 0) = decide (∃ i : Fin m, s.testBit i = true ∧ t.testBit i = true) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff, ne_eq,
    eq_zero_iff (lt_of_le_of_lt Nat.and_le_left hs)]
  simp [Nat.testBit_and]

theorem and_eq_self {m s t : ℕ} (hs : s < 2 ^ m) (ht : t < 2 ^ m) :
    (s &&& t == s) = decide (∀ i : Fin m, s.testBit i = true → t.testBit i = true) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h i hi
    rw [← h, Nat.testBit_and] at hi
    simp_all
  · intro h
    apply eq_of_testBit (lt_of_le_of_lt Nat.and_le_left hs) hs
    intro i
    rw [Nat.testBit_and]
    by_cases h' : s.testBit i = true
    · simp [h', h i h']
    · simp [h']

theorem and_eq_zero {m s t : ℕ} (hs : s < 2 ^ m) :
    (s &&& t == 0) = decide (∀ i : Fin m, ¬ (s.testBit i = true ∧ t.testBit i = true)) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, eq_zero_iff (lt_of_le_of_lt Nat.and_le_left hs)]
  simp [Nat.testBit_and]

/-! ## Families of sets as words -/

theorem two_pow_le {m : ℕ} (hm : m ≤ 6) : 2 ^ m ≤ 64 :=
  (Nat.pow_le_pow_right (by norm_num) hm).trans (by norm_num)

theorem testBit_fam {m : ℕ} (hm : m ≤ 6) (p : ℕ → Bool) (t : ℕ) :
    (fam m p).toNat.testBit t = (decide (t < 2 ^ m) && p t) := by
  have h : bits p (2 ^ m) < 2 ^ 64 :=
    lt_of_lt_of_le (bits_lt _ _) (Nat.pow_le_pow_right (by norm_num) (two_pow_le hm))
  rw [fam, UInt64.toNat_ofNat_of_lt' h, testBit_bits]

theorem famTable_getD {m : ℕ} (p : ℕ → ℕ → Bool) {s : ℕ} (hs : s < 2 ^ m) :
    (famTable m p).getD s 0 = fam m (p s) := by
  rw [famTable, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hs]

/-- `pop` counts the sets of a family. -/
theorem tables_ones (m : ℕ) {y : ℕ} (hy : y < 65536) : (tables m).ones.getD y 0 = ones y 16 := by
  simp only [tables]
  exact onesTable_getD hy

theorem pop_family {m : ℕ} (hm : m ≤ 6) (F : UInt64) (P : Finset (Fin m) → Prop) [DecidablePred P]
    (h : ∀ t < 64, F.toNat.testBit t = decide (t < 2 ^ m ∧ P (toFin m t))) :
    pop (tables m).ones F = (univ.filter P).card := by
  rw [pop_eq (fun y hy => tables_ones m hy), ones_eq_card]
  have e : ((range 64).filter fun t => F.toNat.testBit t = true) =
      (range (2 ^ m)).filter fun t => P (toFin m t) := by
    ext t
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h t h1, decide_eq_true_iff] at h2
      exact h2
    · rintro ⟨h1, h2⟩
      have := two_pow_le hm
      exact ⟨by omega, by rw [h t (by omega)]; simp [h1, h2]⟩
  rw [e]
  apply card_nbij' (toFin m) (code m)
  · intro t ht
    simp only [coe_filter, coe_range, Set.mem_setOf_eq, Set.mem_Iio, mem_univ, true_and] at ht ⊢
    exact ht.2
  · intro c hc
    simp only [coe_filter, coe_range, Set.mem_setOf_eq, Set.mem_Iio, mem_univ, true_and] at hc ⊢
    exact ⟨mem_range.2 (code_lt m c), by rwa [toFin_code]⟩
  · intro t ht
    simp only [coe_filter, coe_range, Set.mem_setOf_eq, Set.mem_Iio] at ht
    exact code_toFin (mem_range.1 ht.1)
  · intro c _; exact toFin_code m c

/-! ## The relation of a number -/

/-- The relation whose row `i` is `row m code i`. -/
def rel (m code : ℕ) (i k : Fin m) : Prop := (row m code i).testBit k = true

instance (m code : ℕ) (i k : Fin m) : Decidable (rel m code i k) :=
  inferInstanceAs (Decidable (_ = true))

theorem zeroRows_lt (m code : ℕ) : zeroRows m code < 2 ^ m := bits_lt _ _

theorem zeroColumns_lt (m code : ℕ) : zeroColumns m code < 2 ^ m := bits_lt _ _

theorem column_lt (m code j : ℕ) : column m code j < 2 ^ m := bits_lt _ _

theorem forall_fin {m : ℕ} (P : ℕ → Prop) : (∀ i < m, P i) ↔ ∀ i : Fin m, P i :=
  ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

theorem exists_fin {m : ℕ} (P : ℕ → Prop) : (∃ i < m, P i) ↔ ∃ i : Fin m, P i :=
  ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩

theorem row_lt (m code i : ℕ) : row m code i < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)

theorem testBit_reach (m code : ℕ) (i j : Fin m) :
    (reach m code i).testBit j = decide (∃ k, rel m code i k ∧ rel m code k j) := by
  rw [reach, testBit_bits, anyBelow_eq]
  simp only [j.2, decide_true, Bool.true_and, Bool.and_eq_true]
  congr 1
  exact propext (exists_fin fun k => (row m code i).testBit k = true ∧ (row m code k).testBit j = true)

theorem testBit_column (m code : ℕ) (k j : Fin m) : (column m code j).testBit k = decide (rel m code k j) := by
  rw [column, testBit_bits]
  simp only [k.2, decide_true, Bool.true_and, rel]
  by_cases h : (row m code k).testBit j = true <;> simp [h]

theorem testBit_zeroRows (m code : ℕ) (i : Fin m) :
    (zeroRows m code).testBit i = decide (∃ j, ¬ ∃ k, rel m code i k ∧ rel m code k j) := by
  rw [zeroRows, testBit_bits, anyBelow_eq]
  simp only [i.2, decide_true, Bool.true_and, Bool.not_eq_true']
  congr 1
  rw [exists_fin fun j => (reach m code i).testBit j = false]
  simp [testBit_reach]

theorem testBit_zeroColumns (m code : ℕ) (j : Fin m) :
    (zeroColumns m code).testBit j = decide (∃ i, ¬ ∃ k, rel m code i k ∧ rel m code k j) := by
  rw [zeroColumns, testBit_bits, anyBelow_eq]
  simp only [j.2, decide_true, Bool.true_and, Bool.not_eq_true']
  congr 1
  rw [exists_fin fun i => (reach m code i).testBit j = false]
  simp [testBit_reach]

theorem two_pow_and {m t : ℕ} (i : Fin m) (ht : t < 2 ^ m) : (2 ^ (i : ℕ) &&& t == 2 ^ (i : ℕ)) = t.testBit i := by
  rw [and_eq_self (Nat.pow_lt_pow_right (by norm_num) i.2) ht]
  simp only [Nat.testBit_two_pow, decide_eq_true_eq]
  cases h : t.testBit i
  · simp only [decide_eq_false_iff_not, not_forall]
    exact ⟨i, rfl, by simp [h]⟩
  · simp only [decide_eq_true_eq]
    intro i' hi'
    rw [← Fin.ext hi']
    exact h

theorem meets_getD {m : ℕ} (hm : m ≤ 6) {s : ℕ} (hs : s < 2 ^ m) (t : ℕ) :
    ((tables m).meets.getD s 0).toNat.testBit t = (decide (t < 2 ^ m) && (s &&& t != 0)) := by
  rw [tables, famTable_getD _ hs, testBit_fam hm]

theorem contains_getD {m : ℕ} (hm : m ≤ 6) {s : ℕ} (hs : s < 2 ^ m) (t : ℕ) :
    ((tables m).contains.getD s 0).toNat.testBit t = (decide (t < 2 ^ m) && (s &&& t == s)) := by
  rw [tables, famTable_getD _ hs, testBit_fam hm]

theorem disjoint_getD {m : ℕ} (hm : m ≤ 6) {s : ℕ} (hs : s < 2 ^ m) (t : ℕ) :
    ((tables m).disjoint.getD s 0).toNat.testBit t = (decide (t < 2 ^ m) && (s &&& t == 0)) := by
  rw [tables, famTable_getD _ hs, testBit_fam hm]

theorem testBit_ite (l : Bool) (x : UInt64) (t : ℕ) :
    (if l then x else 0).toNat.testBit t = (l && x.toNat.testBit t) := by
  cases l <;> simp

theorem mem_C {V : Type*} [Fintype V] (A : V → V → Prop) (l : Prop) (c : Finset V) :
    c ∈ C A l ↔ (∀ i j, (¬ ∃ k, A i k ∧ A k j) → i ∈ c) ∧ ∀ i, (∃ k, A i k ∧ k ∈ c) ∨ (l ∧ i ∈ c) := by
  classical
  simp [C]

theorem mem_R {V : Type*} [Fintype V] (A : V → V → Prop) (l : Prop) (r : Finset V) :
    r ∈ R A l ↔ (∀ i j, (¬ ∃ k, A i k ∧ A k j) → j ∈ r) ∧ ∀ j, (∃ k, k ∈ r ∧ A k j) ∨ (l ∧ j ∈ r) := by
  classical
  simp [R]

/-- The word `famC` is the family `C` of `card_good`. -/
theorem testBit_famC {m : ℕ} (hm : m ≤ 6) (code : ℕ) (l : Bool) {t : ℕ} (ht : t < 64) :
    (famC (tables m) m code l).toNat.testBit t =
      decide (t < 2 ^ m ∧ toFin m t ∈ C (rel m code) (l = true)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, famC, UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true,
    testBit_allBelow _ _ _ ht, decide_eq_true_iff, forall_fin, contains_getD hm (zeroRows_lt m code)]
  by_cases htm : t < 2 ^ m
  · simp only [UInt64.toNat_or, Nat.testBit_or, testBit_ite, meets_getD hm (row_lt _ _ _),
      contains_getD hm (Nat.pow_lt_pow_right (by norm_num) (Fin.is_lt _)), htm, decide_true,
      Bool.true_and, two_pow_and _ htm, and_ne_zero (row_lt m code _), and_eq_self (zeroRows_lt m code) htm,
      testBit_zeroRows, true_and, mem_C, mem_toFin, rel]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun i j h => h1 i (decide_eq_true ⟨j, h⟩), h2⟩,
      fun ⟨h1, h2⟩ => ⟨fun i hd => let ⟨j, h⟩ := of_decide_eq_true hd; h1 i j h, h2⟩⟩
  · simp [htm]

/-- The word `famR` is the family `R` of `card_good`. -/
theorem testBit_famR {m : ℕ} (hm : m ≤ 6) (code : ℕ) (l : Bool) {t : ℕ} (ht : t < 64) :
    (famR (tables m) m code l).toNat.testBit t =
      decide (t < 2 ^ m ∧ toFin m t ∈ R (rel m code) (l = true)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, famR, UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true,
    testBit_allBelow _ _ _ ht, decide_eq_true_iff, forall_fin, contains_getD hm (zeroColumns_lt m code)]
  by_cases htm : t < 2 ^ m
  · simp only [UInt64.toNat_or, Nat.testBit_or, testBit_ite, meets_getD hm (column_lt _ _ _),
      contains_getD hm (Nat.pow_lt_pow_right (by norm_num) (Fin.is_lt _)), htm, decide_true,
      Bool.true_and, two_pow_and _ htm, and_ne_zero (column_lt m code _), testBit_column, and_eq_self (zeroColumns_lt m code) htm,
      testBit_zeroColumns, true_and, mem_R, mem_toFin, rel]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun i j h => h1 j (decide_eq_true ⟨i, h⟩),
        fun j => (h2 j).imp (fun ⟨k, a, b⟩ => ⟨k, b, of_decide_eq_true a⟩) id⟩,
      fun ⟨h1, h2⟩ => ⟨fun j hd => let ⟨i, h⟩ := of_decide_eq_true hd; h1 i j h,
        fun j => (h2 j).imp (fun ⟨k, b, a⟩ => ⟨k, decide_eq_true a, b⟩) id⟩⟩
  · simp [htm]

/-! ## The number of extensions -/

theorem shift_bit (x : UInt64) {t : ℕ} (ht : t < 64) : ((x >>> t.toUInt64) &&& 1 != 0) = x.toNat.testBit t := by
  have h1 : (t.toUInt64).toNat = t := by
    show (UInt64.ofNat t).toNat = t
    rw [UInt64.toNat_ofNat_of_lt' (lt_trans ht (by decide))]
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight, h1,
    Nat.mod_eq_of_lt ht, Nat.testBit_eq_decide_div_mod_eq]
  simp only [UInt64.toNat_one, UInt64.toNat_zero, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, decide_eq_true_eq]
  omega

theorem pop_famC {m : ℕ} (hm : m ≤ 6) (code : ℕ) (l : Bool) :
    pop (tables m).ones (famC (tables m) m code l) = (C (rel m code) (l = true)).card := by
  rw [pop_family hm _ (· ∈ C (rel m code) (l = true)) fun t ht => testBit_famC hm code l ht]
  simp

theorem pop_famR {m : ℕ} (hm : m ≤ 6) (code : ℕ) (l : Bool) :
    pop (tables m).ones (famR (tables m) m code l) = (R (rel m code) (l = true)).card := by
  rw [pop_family hm _ (· ∈ R (rel m code) (l = true)) fun t ht => testBit_famR hm code l ht]
  simp

open Classical in
theorem pop_disjoint {m : ℕ} (hm : m ≤ 6) (code : ℕ) {t : ℕ} (ht : t < 2 ^ m) :
    pop (tables m).ones (famR (tables m) m code false &&& (tables m).disjoint.getD t 0) =
      ((R (rel m code) False).filter fun r => Disjoint r (toFin m t)).card := by
  rw [pop_family hm _ (fun r => r ∈ R (rel m code) False ∧ Disjoint r (toFin m t))]
  · congr 1
    ext r
    simp
  · intro u hu
    rw [UInt64.toNat_and, Nat.testBit_and, testBit_famR hm code false hu, disjoint_getD hm ht]
    by_cases hum : u < 2 ^ m
    · rw [and_eq_zero ht, Bool.eq_iff_iff]
      simp only [hum, Bool.and_eq_true, decide_eq_true_eq, true_and, Bool.false_eq_true, Finset.disjoint_left,
        mem_toFin, Bool.not_eq_true]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun i hi => by simpa [hi] using h2 i⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun i ⟨a, b⟩ => by simp [h2 b] at a⟩
    · simp [hum]

theorem sum_range_toFin {m : ℕ} (f : Finset (Fin m) → ℕ) :
    ∑ t ∈ range (2 ^ m), f (toFin m t) = ∑ c, f c := by
  apply sum_nbij' (toFin m) (code m)
  · intro t _; simp
  · intro c _; simp [code_lt]
  · intro t ht; exact code_toFin (mem_range.1 ht)
  · intro c _; exact toFin_code m c
  · intro t _; rfl

open Classical in
/-- The program counts the extensions of the relation `rel m code`, as in `card_good`. -/
theorem extensions_eq {m : ℕ} (hm : m ≤ 6) (code : ℕ) :
    extensions (tables m) m code =
      (C (rel m code) True).card * (R (rel m code) True).card +
        ((C (rel m code) False).card * (R (rel m code) False).card -
          ∑ c ∈ C (rel m code) False, ((R (rel m code) False).filter fun r => Disjoint r c).card) := by
  have e := pop_famC hm code true
  have e' := pop_famR hm code true
  have f := pop_famC hm code false
  have f' := pop_famR hm code false
  simp only [Bool.false_eq_true] at e e' f f'
  unfold extensions
  dsimp only
  rw [e, e', f, f', sumFrom_eq, zero_add, zero_add, ← range_eq_Ico]
  refine congrArg (fun x => (C (rel m code) True).card * (R (rel m code) True).card +
    ((C (rel m code) False).card * (R (rel m code) False).card - x)) ?_
  have h64 := two_pow_le hm
  have : ∀ t ∈ range (2 ^ m),
      (if (famC (tables m) m code false >>> t.toUInt64) &&& 1 != 0 then
        pop (tables m).ones (famR (tables m) m code false &&& (tables m).disjoint.getD t 0) else 0) =
      (fun c => if c ∈ C (rel m code) False then ((R (rel m code) False).filter fun r => Disjoint r c).card
        else 0) (toFin m t) := by
    intro t ht
    have ht' := mem_range.1 ht
    rw [shift_bit _ (by omega), testBit_famC hm code false (by omega), pop_disjoint hm code ht']
    simp [ht']
  have key := sum_range_toFin (m := m) (fun c => if c ∈ C (rel m code) False then
    ((R (rel m code) False).filter fun r => Disjoint r c).card else 0)
  rw [sum_congr rfl this]
  refine key.trans ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-! ## The sum over the relations -/

theorem testBit_row (m code : ℕ) {i k : ℕ} (hk : k < m) : (row m code i).testBit k = code.testBit (m * i + k) := by
  rw [row, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hk, Nat.add_comm]

open Classical in
/-- The number whose bit `m * i + k` says whether `A i k`. -/
noncomputable def encode (m : ℕ) (A : Fin m → Fin m → Prop) : ℕ :=
  bits (fun p => decide (∃ h : p < m * m, A ⟨p / m, Nat.div_lt_of_lt_mul h⟩ ⟨p % m, Nat.mod_lt _ (by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at h
    · exact hm)⟩)) (m * m)

theorem mul_add_lt {m i k : ℕ} (hi : i < m) (hk : k < m) : m * i + k < m * m :=
  calc m * i + k < m * i + m := by omega
    _ = m * (i + 1) := by ring
    _ ≤ m * m := Nat.mul_le_mul_left m hi

theorem rel_encode (m : ℕ) (A : Fin m → Fin m → Prop) : rel m (encode m A) = A := by
  funext i k
  apply propext
  rw [rel, testBit_row _ _ k.2, encode, testBit_bits]
  have h := mul_add_lt i.2 k.2
  have h1 : (m * i + k) / m = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt k.2, zero_add]
  have h2 : (m * i + k) % m = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
  simp only [h, decide_true, Bool.true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hA⟩
    have e1 : (⟨(m * i + k) / m, Nat.div_lt_of_lt_mul h⟩ : Fin m) = i := Fin.ext h1
    have e2 : (⟨(m * i + k) % m, by omega⟩ : Fin m) = k := Fin.ext h2
    rwa [e1, e2] at hA
  · intro hA
    refine ⟨trivial, ?_⟩
    have e1 : (⟨(m * i + k) / m, Nat.div_lt_of_lt_mul h⟩ : Fin m) = i := Fin.ext h1
    have e2 : (⟨(m * i + k) % m, by omega⟩ : Fin m) = k := Fin.ext h2
    rwa [e1, e2]

theorem encode_rel {m code : ℕ} (hc : code < 2 ^ (m * m)) : encode m (rel m code) = code := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < m * m
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at hp
      · exact hm
    rw [encode, testBit_bits]
    simp only [hp, decide_true, Bool.true_and, rel, exists_prop_of_true hp]
    rw [testBit_row _ _ (Nat.mod_lt _ hm), Nat.div_add_mod]
    simp
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.1 hp)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show encode m (rel m code) < 2 ^ (m * m) from bits_lt _ _) this),
      Nat.testBit_lt_two_pow (by omega)]

theorem encode_lt (m : ℕ) (A : Fin m → Fin m → Prop) : encode m A < 2 ^ (m * m) := bits_lt _ _

theorem sum_relations (m : ℕ) {_ : Fintype (Fin m → Fin m → Prop)} (F : (Fin m → Fin m → Prop) → ℕ) :
    ∑ code ∈ range (2 ^ (m * m)), F (rel m code) = ∑ A, F A := by
  apply sum_nbij' (rel m) (encode m)
  · intro _ _; simp
  · intro A _; simp [encode_lt]
  · intro c hc; exact encode_rel (mem_range.1 hc)
  · intro A _; exact rel_encode m A
  · intro _ _; rfl

/-! ## The parallel sum -/

theorem foldl_add (s : ℕ → ℕ) (n acc : ℕ) :
    (List.range n).foldl (fun a h => a + s h) acc = acc + ∑ h ∈ range n, s h := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, sum_range_succ]
    simp [Nat.add_assoc]

theorem parallelSum_eq (f : ℕ → ℕ) (k : ℕ) : parallelSum f k = ∑ i ∈ range k, f i := by
  have hs : ∀ h, sumFrom f (h * k / 64) ((h + 1) * k / 64 - h * k / 64) 0 =
      ∑ i ∈ Ico (h * k / 64) ((h + 1) * k / 64), f i := by
    intro h
    have : h * k / 64 ≤ (h + 1) * k / 64 := Nat.div_le_div_right (Nat.mul_le_mul_right k (by omega))
    rw [sumFrom_eq, zero_add, Nat.add_sub_cancel' this]
  have ht : ∀ H, ∑ h ∈ range H, ∑ i ∈ Ico (h * k / 64) ((h + 1) * k / 64), f i = ∑ i ∈ Ico 0 (H * k / 64), f i := by
    intro H
    induction H with
    | zero => simp
    | succ H ih =>
      rw [sum_range_succ, ih, sum_Ico_consecutive _ (Nat.zero_le _)
        (Nat.div_le_div_right (Nat.mul_le_mul_right k (by omega)))]
  unfold parallelSum
  rw [List.foldl_map]
  change (List.range 64).foldl (fun acc h => acc + sumFrom f (h * k / 64) ((h + 1) * k / 64 - h * k / 64) 0) 0 = _
  rw [foldl_add, zero_add]
  simp only [hs]
  rw [ht, range_eq_Ico, show 64 * k / 64 = k by omega]

/-! ## The number of matrices -/

theorem good_equiv {V W : Type*} (e : V ≃ W) (M : V → V → Prop) :
    Good (fun a b => M (e.symm a) (e.symm b)) ↔ Good M := by
  constructor
  · intro h i j
    obtain ⟨k, h1, h2⟩ := h (e i) (e j)
    exact ⟨e.symm k, by simpa using h1, by simpa using h2⟩
  · intro h i j
    obtain ⟨k, h1, h2⟩ := h (e.symm i) (e.symm j)
    exact ⟨e k, by simpa using h1, by simpa using h2⟩

open Classical in
/-- `total m` is the number of binary matrices of order `m + 1` whose square has no zero entry, for `m ≤ 6`. -/
theorem card_eq_total {m : ℕ} (hm : m ≤ 6) :
    (univ.filter fun M : Fin (m + 1) → Fin (m + 1) → Prop => Good M).card = total m := by
  have e : (univ.filter fun M : Fin (m + 1) → Fin (m + 1) → Prop => Good M).card =
      (univ.filter fun M : Option (Fin m) → Option (Fin m) → Prop => Good M).card := by
    apply card_nbij' (fun M a b => M ((finSuccEquiv m).symm a) ((finSuccEquiv m).symm b))
      (fun M a b => M (finSuccEquiv m a) (finSuccEquiv m b))
    · intro M hM
      simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hM ⊢
      exact (good_equiv (finSuccEquiv m) M).2 hM
    · intro M hM
      simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hM ⊢
      exact (good_equiv (finSuccEquiv m).symm M).2 hM
    · intro M _; funext a b; simp
    · intro M _; funext a b; simp
  rw [e]
  convert card_good (V := Fin m) using 1
  · exact card_nbij' id id (fun M hM => by simpa using hM) (fun M hM => by simpa using hM)
      (fun _ _ => rfl) (fun _ _ => rfl)
  unfold total
  dsimp only
  rw [parallelSum_eq]
  refine Eq.trans ?_ (sum_relations m _)
  refine sum_congr rfl fun code _ => ?_
  rw [extensions_eq hm code]
  congr 2
  refine sum_congr rfl fun c _ => ?_
  congr 1
  ext r
  simp only [mem_filter]

open Classical in
/-- If every value printed by the program equals the table, the table is correct. -/
theorem values (h : ∀ x ∈ table, total x.1 = x.2) :
    ∀ x ∈ table, (univ.filter fun M : Fin (x.1 + 1) → Fin (x.1 + 1) → Prop => Good M).card = x.2 := by
  intro x hx
  have hm : x.1 ≤ 6 := by
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  rw [card_eq_total hm, h x hx]

end SquareWithoutZeros
