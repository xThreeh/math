import AttackingKings.Rows
import AttackingKings.Program
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Attacking pairs of kings, one square at a time

The squares are added in reading order. A new square can attack only the previous square of its row and three squares
of the row above, all among the last `n + 1` squares. A program keeps, for each occupation of those `n + 1` squares,
the number of placements with `j ≤ 4` attacking pairs, and `count_eq` proves that it counts the placements. -/

namespace AttackingKings

open Finset

/-! ## Squares by their index -/

/-- The square of index `i` in reading order on a board with `n` columns. -/
def cell (n i : ℕ) : ℕ × ℕ := (i / n, i % n)

/-- The attacking pairs of a set of indices. -/
def pairsOf (n : ℕ) (T : Finset ℕ) : ℕ :=
  ∑ i ∈ T, ∑ k ∈ T, if Attack (cell n i) (cell n k) then 1 else 0

theorem cell_injective {n : ℕ} (hn : 0 < n) : Function.Injective (cell n) := by
  intro i k h
  simp only [cell, Prod.mk.injEq] at h
  rw [← Nat.div_add_mod i n, ← Nat.div_add_mod k n, h.1, h.2]

theorem pairs_image {n : ℕ} (hn : 0 < n) (T : Finset ℕ) : pairs (T.image (cell n)) = pairsOf n T := by
  rw [pairs_eq, pairsOf, sum_image fun x _ y _ h => cell_injective hn h]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_image fun x _ y _ h => cell_injective hn h]

/-- A square never attacks a square before it. -/
theorem not_attack_of_le {n i k : ℕ} (h : i ≤ k) : ¬ Attack (cell n k) (cell n i) := by
  rintro ⟨h1, -⟩
  simp only [cell] at h1
  have e1 := Nat.div_add_mod i n
  have e2 := Nat.div_add_mod k n
  have m1 : i / n ≤ k / n := Nat.div_le_div_right h
  rcases h1 with h1 | ⟨h1, h2⟩
  · omega
  · rw [h1] at e2
    omega

/-- The pairs added by the square `k`, after all the squares of `T`. -/
theorem pairsOf_insert {n k : ℕ} {T : Finset ℕ} (hT : ∀ i ∈ T, i < k) :
    pairsOf n (insert k T) = pairsOf n T + ∑ i ∈ T, if Attack (cell n i) (cell n k) then 1 else 0 := by
  have hk : k ∉ T := fun h => (hT k h).false
  rw [pairsOf, sum_insert hk, sum_insert hk, if_neg (not_attack_of_le le_rfl), zero_add,
    sum_eq_zero fun i hi => if_neg (not_attack_of_le (hT i hi).le), zero_add, pairsOf, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_insert hk, add_comm]

/-! ## The squares that attack a new square -/

theorem mul_cases (n a b : ℕ) :
    (b = a ∧ n * b = n * a) ∨ (b = a + 1 ∧ n * b = n * a + n) ∨ (a + 2 ≤ b ∧ n * a + 2 * n ≤ n * b) ∨
      (b < a ∧ n * b + n ≤ n * a) := by
  rcases lt_trichotomy b a with h | rfl | h
  · right; right; right
    refine ⟨h, ?_⟩
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    exact this
  · left; exact ⟨rfl, rfl⟩
  · rcases Nat.lt_or_ge b (a + 2) with h' | h'
    · right; left
      obtain rfl : b = a + 1 := by omega
      exact ⟨rfl, by ring⟩
    · right; right; left
      refine ⟨h', ?_⟩
      have := Nat.mul_le_mul_left n h'
      rw [Nat.mul_add] at this
      omega

/-- The squares before `k` that attack it: the previous one of its row and three of the row above. -/
theorem attack_iff {n i k : ℕ} (hn : 3 ≤ n) (hik : i < k) :
    Attack (cell n i) (cell n k) ↔
      (k % n ≠ 0 ∧ i + 1 = k) ∨ (n ≤ k ∧ k % n ≠ 0 ∧ i + n + 1 = k) ∨ (n ≤ k ∧ i + n = k) ∨
        (n ≤ k ∧ k % n + 1 < n ∧ i + n = k + 1) := by
  have e1 := Nat.div_add_mod i n
  have e2 := Nat.div_add_mod k n
  have l1 := Nat.mod_lt i (by omega : 0 < n)
  have l2 := Nat.mod_lt k (by omega : 0 < n)
  simp only [Attack, cell]
  generalize i / n = a at *
  generalize k / n = b at *
  generalize i % n = x at *
  generalize k % n = y at *
  have hb : (b = 0 ∧ n * b = 0) ∨ (1 ≤ b ∧ n ≤ n * b) := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · left; simp
    · right; exact ⟨h, by simpa using Nat.mul_le_mul_left n h⟩
  rcases mul_cases n a b with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
  rcases hb with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
  · generalize n * a = A at *
    generalize n * b = B at *
    subst e1 e2
    omega

/-! ## The occupation of the last `n + 1` squares -/

/-- The occupation of the squares `k - n - 1, …, k - 1` of `T`, as the bits `0, …, n` of a number. -/
def win (n : ℕ) (T : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => win n T k / 2 + if k ∈ T then 2 ^ n else 0

theorem win_lt (n : ℕ) (T : Finset ℕ) (k : ℕ) : win n T k < 2 ^ (n + 1) := by
  induction k with
  | zero => simp [win]
  | succ k ih =>
    rw [win, pow_succ] at *
    have : win n T k / 2 < 2 ^ n := by omega
    split_ifs <;> omega

theorem win_congr {n k : ℕ} {T T' : Finset ℕ} (h : ∀ i < k, (i ∈ T ↔ i ∈ T')) : win n T k = win n T' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [win, win, ih fun i hi => h i (by omega)]
    simp only [h k (by omega)]

theorem testBit_win (n : ℕ) (T : Finset ℕ) (k t : ℕ) :
    (win n T k).testBit t = true ↔ t ≤ n ∧ n + 1 ≤ k + t ∧ k + t - (n + 1) ∈ T := by
  induction k generalizing t with
  | zero =>
    simp only [win, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
    intro h1 h2
    omega
  | succ k ih =>
    have hw := win_lt n T k
    rw [pow_succ] at hw
    have hd : win n T k / 2 < 2 ^ n := by omega
    rw [win]
    rcases lt_trichotomy t n with h | rfl | h
    · split_ifs with hk
      · rw [add_comm, Nat.testBit_two_pow_add_gt h, Nat.testBit_div_two, ih]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by rwa [show k + 1 + t - (n + 1) = k + (t + 1) - (n + 1) by omega]⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by rwa [show k + (t + 1) - (n + 1) = k + 1 + t - (n + 1) by omega] at *⟩
      · rw [add_zero, Nat.testBit_div_two, ih]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by rwa [show k + 1 + t - (n + 1) = k + (t + 1) - (n + 1) by omega]⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by rwa [show k + (t + 1) - (n + 1) = k + 1 + t - (n + 1) by omega] at *⟩
    · have e : k + 1 + t - (t + 1) = k := by omega
      rw [e]
      split_ifs with hk
      · rw [add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hd]
        simp [hk]
      · rw [add_zero, Nat.testBit_lt_two_pow hd]
        simp [hk]
    · have : win n T k / 2 + (if k ∈ T then 2 ^ n else 0) < 2 ^ t := by
        have : 2 ^ (n + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h
        rw [pow_succ] at this
        split_ifs <;> omega
      rw [Nat.testBit_lt_two_pow this]
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro h1
      omega

theorem sum_single (T : Finset ℕ) (c : Prop) [Decidable c] (d k : ℕ) :
    (∑ i ∈ T, if c ∧ i + d = k then 1 else 0) = if c ∧ d ≤ k ∧ k - d ∈ T then 1 else 0 := by
  by_cases hc : c
  · by_cases hd : d ≤ k
    · have : ∀ i, (i + d = k ↔ k - d = i) := fun i => by omega
      simp only [hc, true_and, this, hd, sum_ite_eq]
    · rw [sum_eq_zero fun i _ => if_neg (by omega), if_neg (by tauto)]
  · rw [sum_eq_zero fun i _ => if_neg (by tauto), if_neg (by tauto)]

theorem sum_attack {n k : ℕ} (hn : 3 ≤ n) {T : Finset ℕ} (hT : ∀ i ∈ T, i < k) :
    (∑ i ∈ T, if Attack (cell n i) (cell n k) then 1 else 0) = gain n k (win n T k) := by
  have h : ∀ i ∈ T, (if Attack (cell n i) (cell n k) then 1 else 0) =
      (if k % n ≠ 0 ∧ i + 1 = k then 1 else 0) + (if (n ≤ k ∧ k % n ≠ 0) ∧ i + (n + 1) = k then 1 else 0) +
        (if n ≤ k ∧ i + n = k then 1 else 0) + (if (n ≤ k ∧ k % n + 1 < n) ∧ i + (n - 1) = k then 1 else 0) := by
    intro i hi
    have hiff := attack_iff hn (hT i hi)
    generalize k % n = y at *
    by_cases hA : Attack (cell n i) (cell n k)
    · rw [if_pos hA]
      have := hiff.1 hA
      split_ifs <;> omega
    · rw [if_neg hA]
      have := mt hiff.2 hA
      split_ifs <;> omega
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_single, sum_single, sum_single,
    sum_single, gain]
  have hk : ∀ t, n + 1 ≤ k + t → ((win n T k).testBit t = true ↔ t ≤ n ∧ k + t - (n + 1) ∈ T) := fun t ht => by
    rw [testBit_win]; tauto
  congr 1; congr 1; congr 1
  · by_cases h : k % n ≠ 0
    · have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h'
        · simp at h
        · exact h'
      have := hk n (by omega)
      rw [show k + n - (n + 1) = k - 1 by omega] at this
      simp only [h, hk1, this, le_refl, true_and, not_false_eq_true]
    · simp [h]
  · by_cases h : n ≤ k ∧ k % n ≠ 0
    · have h1 : n + 1 ≤ k := by
        have e := Nat.div_add_mod k n
        rcases Nat.eq_zero_or_pos (k / n) with h' | h'
        · rw [h', mul_zero, zero_add] at e
          have := Nat.mod_lt k (by omega : 0 < n)
          omega
        · have := Nat.le_mul_of_pos_right n h'
          have h2 := h.2
          generalize n * (k / n) = B at *
          generalize k % n = y at *
          omega
      have := hk 0 (by omega)
      rw [show k + 0 - (n + 1) = k - (n + 1) by omega] at this
      simp only [h.1, h.2, h1, this, true_and, Nat.zero_le, not_false_eq_true]
    · simp only [not_and_or] at h
      rcases h with h | h <;> simp [h]
  · by_cases h : n ≤ k
    · have := hk 1 (by omega)
      rw [show k + 1 - (n + 1) = k - n by omega] at this
      simp only [h, this, true_and, show 1 ≤ n by omega]
    · simp [h]
  · by_cases h : n ≤ k ∧ k % n + 1 < n
    · have := hk 2 (by omega)
      rw [show k + 2 - (n + 1) = k - (n - 1) by omega] at this
      simp only [h.1, h.2, this, true_and, show 2 ≤ n by omega, show n - 1 ≤ k by omega]
    · simp only [not_and_or] at h
      rcases h with h | h
      · simp [h]
      · simp [h]

/-! ## The counts and their recurrence -/

open Classical in
/-- The sets of squares among the first `k` whose last `n + 1` squares are occupied as in `m`, with `j` attacking
pairs. -/
noncomputable def G (n k m j : ℕ) : ℕ :=
  ∑ T ∈ (range k).powerset, if win n T k = m ∧ pairsOf n T = j then 1 else 0

/-- The two counts of one set `T`, with `w` its occupation and `P` its pairs, split by the occupation before. -/
theorem point (g : ℕ → ℕ) {n w m P j : ℕ} (hw : w < 2 ^ (n + 1)) (hm : m < 2 ^ (n + 1)) :
    ((if w / 2 = m ∧ P = j then 1 else 0) + (if w / 2 + 2 ^ n = m ∧ P + g w = j then 1 else 0) : ℕ) =
      if m.testBit n = true then
        (if w = 2 * (m % 2 ^ n) ∧ P = j - g (2 * (m % 2 ^ n)) ∧ g (2 * (m % 2 ^ n)) ≤ j then 1 else 0) +
          (if w = 2 * (m % 2 ^ n) + 1 ∧ P = j - g (2 * (m % 2 ^ n) + 1) ∧ g (2 * (m % 2 ^ n) + 1) ≤ j then 1 else 0)
      else (if w = 2 * (m % 2 ^ n) ∧ P = j then 1 else 0) + (if w = 2 * (m % 2 ^ n) + 1 ∧ P = j then 1 else 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  have e := Nat.div_add_mod m (2 ^ n)
  have l := Nat.mod_lt m (Nat.two_pow_pos n)
  have d : m / 2 ^ n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]
    rw [pow_succ] at hm
    omega
  rw [pow_succ] at hw hm
  generalize m / 2 ^ n = q at *
  generalize m % 2 ^ n = r at *
  generalize 2 ^ n = Q at *
  generalize hA : g (2 * r) = A
  generalize hB : g (2 * r + 1) = B
  interval_cases q
  all_goals
    rcases Nat.lt_trichotomy w (2 * r) with h | rfl | h
    · split_ifs <;> omega
    · rw [hA]; split_ifs <;> omega
    · rcases eq_or_ne w (2 * r + 1) with rfl | h'
      · rw [hB]; split_ifs <;> omega
      · split_ifs <;> omega

open Classical in
theorem G_succ {n k m j : ℕ} (hn : 3 ≤ n) (hm : m < 2 ^ (n + 1)) :
    G n (k + 1) m j =
      if m.testBit n = true then
        (if gain n k (2 * (m % 2 ^ n)) ≤ j then G n k (2 * (m % 2 ^ n)) (j - gain n k (2 * (m % 2 ^ n))) else 0) +
          (if gain n k (2 * (m % 2 ^ n) + 1) ≤ j then
            G n k (2 * (m % 2 ^ n) + 1) (j - gain n k (2 * (m % 2 ^ n) + 1)) else 0)
      else G n k (2 * (m % 2 ^ n)) j + G n k (2 * (m % 2 ^ n) + 1) j := by
  have hk : k ∉ range k := by simp
  have h1 : ∀ T ∈ (range k).powerset, win n T (k + 1) = win n T k / 2 := fun T hT => by
    rw [win, if_neg fun h => by simpa using mem_powerset.1 hT h, add_zero]
  have h2 : ∀ T ∈ (range k).powerset, win n (insert k T) (k + 1) = win n T k / 2 + 2 ^ n := fun T hT => by
    rw [win, if_pos (mem_insert_self k T), win_congr fun i hi => ?_]
    simp only [mem_insert]
    constructor
    · rintro (h | h)
      · omega
      · exact h
    · exact Or.inr
  have h3 : ∀ T ∈ (range k).powerset, pairsOf n (insert k T) = pairsOf n T + gain n k (win n T k) :=
    fun T hT => by
      have hT' : ∀ i ∈ T, i < k := fun i hi => by simpa using mem_powerset.1 hT hi
      rw [pairsOf_insert hT', sum_attack hn hT']
  have e1 : (∑ T ∈ (range k).powerset, if win n T (k + 1) = m ∧ pairsOf n T = j then 1 else 0) =
      ∑ T ∈ (range k).powerset, if win n T k / 2 = m ∧ pairsOf n T = j then 1 else 0 :=
    sum_congr rfl fun T hT => by rw [h1 T hT]
  have e2 : (∑ T ∈ (range k).powerset,
      if win n (insert k T) (k + 1) = m ∧ pairsOf n (insert k T) = j then 1 else 0) =
      ∑ T ∈ (range k).powerset, if win n T k / 2 + 2 ^ n = m ∧ pairsOf n T + gain n k (win n T k) = j then 1 else 0 :=
    sum_congr rfl fun T hT => by rw [h2 T hT, h3 T hT]
  rw [G, range_add_one, sum_powerset_insert hk, e1, e2, ← sum_add_distrib,
    sum_congr rfl fun T _ => point (gain n k) (win_lt n T k) hm]
  set q := 2 * (m % 2 ^ n)
  by_cases hb : m.testBit n = true
  · simp only [hb, if_true]
    rw [sum_add_distrib]
    congr 1
    · by_cases hg : gain n k q ≤ j
      · rw [if_pos hg, G]
        exact sum_congr rfl fun T _ => by simp only [hg, and_true]
      · rw [if_neg hg]
        exact sum_eq_zero fun T _ => if_neg (by tauto)
    · by_cases hg : gain n k (q + 1) ≤ j
      · rw [if_pos hg, G]
        exact sum_congr rfl fun T _ => by simp only [hg, and_true]
      · rw [if_neg hg]
        exact sum_eq_zero fun T _ => if_neg (by tauto)
  · simp only [hb, if_false, Bool.false_eq_true]
    rw [sum_add_distrib, G, G]

/-! ## The program -/

theorem pw (k : ℕ) : Nat.pow 2 k = 2 ^ k := rfl

theorem total_eq (f : ℕ → ℕ) (N : ℕ) : total f N = ∑ m ∈ range N, f m := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [total, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, sum_range_succ]

theorem val_ofFn {N : ℕ} (f : Fin N → ℕ) (m j : ℕ) (h : 5 * m + j < N) : val (Array.ofFn f) m j = f ⟨5 * m + j, h⟩ := by
  rw [val, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [h]

theorem val_run {n : ℕ} (hn : 3 ≤ n) (k : ℕ) {m j : ℕ} (hm : m < 2 ^ (n + 1)) (hj : j < 5) :
    val (run n k) m j = G n k m j := by
  induction k generalizing m j with
  | zero =>
    rw [run, val_ofFn _ _ _ (by simp only [pw]; omega), G]
    simp only [range_zero, powerset_empty, sum_singleton, win, pairsOf, sum_empty]
    by_cases h : m = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have h1 : (5 * m + j = 0) = False := by simp only [eq_iff_iff, iff_false]; omega
      have h2 : (0 = m ∧ 0 = j) = False := by simp only [eq_iff_iff, iff_false]; omega
      simp only [Fin.val_mk, h1, h2, if_false]
  | succ k ih =>
    rw [run, next, val_ofFn _ _ _ (by simp only [pw]; omega), G_succ hn hm]
    simp only [pw, show (5 * m + j) / 5 = m by omega, show (5 * m + j) % 5 = j by omega]
    have hq : 2 * (m % 2 ^ n) + 1 < 2 ^ (n + 1) := by
      have := Nat.mod_lt m (Nat.two_pow_pos n)
      rw [pow_succ]; omega
    have hq0 : 2 * (m % 2 ^ n) < 2 ^ (n + 1) := by omega
    split_ifs <;> simp (disch := first | assumption | omega) only [ih]

open Classical in
theorem sum_G (n k j : ℕ) :
    ∑ m ∈ range (2 ^ (n + 1)), G n k m j = ((range k).powerset.filter fun T => pairsOf n T = j).card := by
  simp only [G]
  rw [sum_comm, card_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : pairsOf n T = j
  · simp only [h, and_true, if_true]
    rw [sum_ite_eq]
    simp [win_lt]
  · simp [h]

theorem lt_square {n a b : ℕ} (ha : a < n) (hb : b < n) : a * n + b < n * n :=
  calc a * n + b < a * n + n := by omega
    _ = (a + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n ha

theorem cell_index {n a b : ℕ} (hb : b < n) : cell n (a * n + b) = (a, b) := by
  have hn0 : 0 < n := by omega
  simp only [cell, Prod.ext_iff]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hb, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- The program counts the placements of kings on the `n × n` board with `j ≤ 4` attacking pairs. -/
theorem count_eq {n j : ℕ} (hn : 3 ≤ n) (hj : j < 5) : count n j = e n (n - 1) j := by
  rw [count, pw, total_eq, sum_congr rfl fun m hm => val_run hn _ (mem_range.1 hm) hj, sum_G, e,
    show n - 1 + 1 = n by omega]
  have hn0 : 0 < n := by omega
  symm
  refine card_bij' (fun S _ => (range (n * n)).filter fun i => cell n i ∈ S) (fun T _ => T.image (cell n))
    ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS ⊢
    refine ⟨filter_subset _ _, ?_⟩
    rw [← pairs_image hn0, ← hS.2]
    congr 1
    ext p
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨_, h⟩, rfl⟩; exact h
    · intro hp
      have := hS.1 hp
      simp only [board, mem_product, mem_range] at this
      exact ⟨p.1 * n + p.2, ⟨lt_square this.1 this.2, by rw [cell_index this.2]; exact hp⟩, cell_index this.2⟩
  · intro T hT
    simp only [mem_filter, mem_powerset] at hT ⊢
    refine ⟨fun p hp => ?_, by rw [pairs_image hn0, hT.2]⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    have := mem_range.1 (hT.1 hi)
    simp only [board, cell, mem_product, mem_range]
    exact ⟨Nat.div_lt_of_lt_mul this, Nat.mod_lt _ hn0⟩
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS
    ext p
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨_, h⟩, rfl⟩; exact h
    · intro hp
      have := hS.1 hp
      simp only [board, mem_product, mem_range] at this
      exact ⟨p.1 * n + p.2, ⟨lt_square this.1 this.2, by rw [cell_index this.2]; exact hp⟩, cell_index this.2⟩
  · intro T hT
    simp only [mem_filter, mem_powerset] at hT
    ext i
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨_, k, hk, h⟩
      rwa [← cell_injective hn0 h]
    · intro hi
      exact ⟨mem_range.1 (hT.1 hi), i, hi, rfl⟩

/-- The placements of kings on the `n × n` board with at most `K` attacking pairs. -/
def atMost (K n : ℕ) : ℕ := ∑ j ∈ range (K + 1), e n (n - 1) j

theorem upTo_eq (n : ℕ) : upTo n = (count n 0 + count n 1 + count n 2, count n 0 + count n 1 + count n 2 + count n 3,
    count n 0 + count n 1 + count n 2 + count n 3 + count n 4) := rfl

/-- If the program answers `true`, the table of the paper is correct. -/
theorem table_of_check (h : check = true) :
    ∀ x ∈ table, atMost 2 x.1 = x.2.1 ∧ atMost 3 x.1 = x.2.2.1 ∧ atMost 4 x.1 = x.2.2.2 := by
  intro x hx
  have hc := List.all_eq_true.1 h x hx
  rw [beq_iff_eq, upTo_eq] at hc
  have h3 : 3 ≤ x.1 := by
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  simp only [atMost, sum_range_succ, range_zero, sum_empty, zero_add, ← count_eq h3 (by norm_num : 0 < 5),
    ← count_eq h3 (by norm_num : 1 < 5), ← count_eq h3 (by norm_num : 2 < 5), ← count_eq h3 (by norm_num : 3 < 5),
    ← count_eq h3 (by norm_num : 4 < 5), ← hc]
  exact ⟨trivial, trivial, trivial⟩

end AttackingKings
