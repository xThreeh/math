import GraphicalPartitionsFormula.Decompose
import GraphicalPartitionsFormula.Table

/-!
# What the program computes

`run p` gives the number of graphical partitions of `2t` modulo `p`, for `1 ≤ t ≤ 860` (`run_eq_g`).
-/

open Finset

set_option linter.unusedSimpArgs false

namespace GraphicalPartitionsFormula.Kohnert

open Pairs

theorem toArray_getD {α : Type} (xs : List α) (i : ℕ) (d : α) : xs.toArray.getD i d = xs.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem getD_map_range {α : Type} (f : ℕ → α) (N i : ℕ) (d : α) :
    ((List.range N).map f).getD i d = if i < N then f i else d := by
  split_ifs with h <;> simp [List.getD_eq_getElem?_getD, List.getElem?_range, h]

/-- The sums of the numbers `Pf`. -/
def S (m n k l : ℕ) : ℕ := ∑ i ∈ range (k + 1), ∑ j ∈ range (l + 1), Pf m i n j

theorem pf_gt {m n : ℕ} (h : m < n) (k l : ℕ) : Pf m k n l = 0 := by
  cases k with
  | zero => rw [pf_zero, if_neg (by omega)]
  | succ k => rw [pf_succ, if_neg (by omega)]

theorem S_gt {m n : ℕ} (h : m < n) (k l : ℕ) : S m n k l = 0 :=
  sum_eq_zero fun i _ => sum_eq_zero fun j _ => pf_gt h i j

theorem pf_pos (m k n l : ℕ) (hk : 1 ≤ k) :
    Pf m k n l = if n ≤ m ∧ k ≤ m ∧ l ≤ n then S (m - k) (n - l) k l else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [pf_succ]
  rfl

/-- The layer `L` has the sums of the weight `m`, modulo `p`. -/
def Good (p m : ℕ) (L : Layer) : Prop :=
  ∀ n k l, m + n ≤ W → k ≤ D → l ≤ D → getS L n k l = S m n k l % p

theorem pval_eq {p m n k l : ℕ} {src : Layer} (hp : 1 < p) (hmn : m + n ≤ W) (hk : k ≤ D) (hl : l ≤ D)
    (hsrc : 1 ≤ k → k ≤ m → Good p (m - k) src) : pval m n k l src = Pf m k n l % p := by
  unfold pval
  by_cases hk0 : k = 0
  · subst hk0
    rw [if_pos rfl, pf_zero]
    split_ifs <;> simp [Nat.mod_eq_of_lt hp]
  · rw [if_neg hk0, pf_pos _ _ _ _ (by omega)]
    split_ifs with hc
    · exact hsrc (by omega) hc.2.1 _ _ _ (by omega) hk hl
    · simp

/-! ### Running sums and rows -/

theorem length_runSum (p a : ℕ) (xs : List ℕ) : (runSum p a xs).length = xs.length := by
  induction xs generalizing a <;> simp [runSum, *]

theorem runSum_getD (p a : ℕ) (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    (runSum p a xs).getD i 0 = (a + ∑ j ∈ range (i + 1), xs.getD j 0) % p := by
  induction xs generalizing a i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [runSum]
    | succ i =>
      simp only [runSum, List.getD_cons_succ]
      rw [ih _ _ (by simp at hi; omega), sum_range_succ' _ (i + 1)]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [Nat.mod_add_mod]
      congr 1
      omega

/-- Row `k` of the layer of weight `m`, for `n`. -/
def R (p m n k : ℕ) : List ℕ := (List.range (D + 1)).map fun l => S m n k l % p

/-- The row before the row `k`. -/
def prevRow (p m n k : ℕ) : List ℕ := if k = 0 then List.replicate (D + 1) 0 else R p m n (k - 1)

theorem S_succ (m n k l : ℕ) : S m n (k + 1) l = S m n k l + ∑ j ∈ range (l + 1), Pf m (k + 1) n j := by
  rw [S, sum_range_succ]
  rfl

theorem S_zero (m n l : ℕ) : S m n 0 l = ∑ j ∈ range (l + 1), Pf m 0 n j := by
  simp [S]

theorem row_eq {p m n k : ℕ} {src : Layer} (hp : 1 < p) (hmn : m + n ≤ W) (hk : k ≤ D)
    (hsrc : 1 ≤ k → k ≤ m → Good p (m - k) src) :
    List.zipWith (fun a b => (a + b) % p) (prevRow p m n k)
      (runSum p 0 ((List.range (D + 1)).map fun l => pval m n k l src)) = R p m n k := by
  have hlen : (prevRow p m n k).length = D + 1 := by
    unfold prevRow R; split_ifs <;> simp
  refine List.ext_getElem (by simp [hlen, length_runSum, R]) fun l h1 h2 => ?_
  have hl : l < D + 1 := by simpa [R] using h2
  have e : ∑ j ∈ range (l + 1), ((List.range (D + 1)).map fun l => pval m n k l src).getD j 0 =
      ∑ j ∈ range (l + 1), Pf m k n j % p := by
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [getD_map_range, if_pos (by omega), pval_eq hp hmn hk (by omega) hsrc]
  rw [List.getElem_zipWith]
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0,
    runSum_getD _ _ _ _ (by simpa using hl), e, zero_add, ← Finset.sum_nat_mod]
  simp only [R, getD_map_range, if_pos hl]
  unfold prevRow
  split_ifs with hk0
  · subst hk0
    rw [S_zero]
    simp [List.getD_replicate]
  · simp only [R, getD_map_range, if_pos hl]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, S_succ, ← Nat.add_mod]

theorem rows_eq {p m n : ℕ} {srcs : Array Layer} (hp : 1 < p) (hmn : m + n ≤ W)
    (hgood : ∀ k, 1 ≤ k → k ≤ D → k ≤ m → Good p (m - k) (srcs.getD (k - 1) #[])) :
    ∀ fuel k, k + fuel ≤ D + 1 →
      rows p m n srcs (prevRow p m n k) fuel k = (List.range fuel).map fun i => (R p m n (k + i)).toArray := by
  intro fuel
  induction fuel with
  | zero => intro k _; rfl
  | succ fuel ih =>
    intro k hk
    rw [rows, row_eq hp hmn (by omega) fun h1 h2 => hgood k h1 (by omega) h2]
    have : R p m n k = prevRow p m n (k + 1) := by simp [prevRow]
    dsimp only
    rw [this, ih (k + 1) (by omega), ← this, List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]
    congr 2
    omega

theorem layer_good {p m : ℕ} {win : Array Layer} (hp : 1 < p) (hm : m ≤ W)
    (hgood : ∀ k, 1 ≤ k → k ≤ D → k ≤ m → Good p (m - k) (win.getD (k - 1) #[])) : Good p m (layer p m win) := by
  intro n k l hmn hk hl
  unfold getS layer
  rw [toArray_getD ((List.range (W / 2 + 1)).map _), getD_map_range]
  by_cases hn : n ≤ m
  · have hn2 : n < W / 2 + 1 := by unfold W at hmn ⊢; omega
    rw [if_pos hn2, if_pos ⟨hn, hmn⟩]
    have := rows_eq hp hmn hgood (D + 1) 0 (by omega)
    unfold prevRow at this
    rw [if_pos rfl] at this
    rw [this, toArray_getD ((List.range (D + 1)).map _), getD_map_range, if_pos (by omega), zero_add,
      toArray_getD (R p m n k), R, getD_map_range, if_pos (by omega)]
  · rw [S_gt (by omega), Nat.zero_mod]
    split_ifs with h1 h2
    · exact absurd h2.1 hn
    · simp
    · simp

/-! ### The contributions -/

/-- What the weight `m` adds to the number for `2t`. -/
def cspec (m t : ℕ) : ℕ :=
  ∑ d' ∈ range 41, if (d' + 1) * d' + m ≤ 2 * t then
    ∑ k ∈ range (d' + 2), Pf m k (2 * t - (d' + 1) * d' - m) (d' + 1) else 0

theorem mod_sub (p x b y : ℕ) (hp : 0 < p) : (x % p + (b + y) % p + p - b % p) % p = (x + y) % p := by
  have hu := Nat.mod_lt b hp
  have hv := Nat.mod_lt y hp
  have hw := Nat.mod_lt x hp
  rw [Nat.add_mod b y, Nat.add_mod x y]
  by_cases h : b % p + y % p < p
  · rw [Nat.mod_eq_of_lt h, show x % p + (b % p + y % p) + p - b % p = x % p + y % p + p by omega,
      Nat.add_mod_right]
  · have e : (b % p + y % p) % p = b % p + y % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e, show x % p + (b % p + y % p - p) + p - b % p = x % p + y % p by omega]

theorem S_diag (m n d : ℕ) : S m n (d + 1) (d + 1) = S m n (d + 1) d + ∑ k ∈ range (d + 2), Pf m k n (d + 1) := by
  rw [S, S, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_range_succ _ _

theorem contrib_eq {p m t : ℕ} {L : Layer} (hp : 1 < p) (hL : Good p m L) (ht : 2 * t ≤ W) :
    contrib p m t L = cspec m t % p := by
  unfold contrib cspec
  have key : ∀ j ≤ D, (List.range j).foldl (fun s d' =>
      if (d' + 1) * (d' + 1 - 1) + m ≤ 2 * t then
        (s + getS L (2 * t - (d' + 1) * (d' + 1 - 1) - m) (d' + 1) (d' + 1) + p -
          getS L (2 * t - (d' + 1) * (d' + 1 - 1) - m) (d' + 1) (d' + 1 - 1)) % p
      else s) 0 =
      (∑ d' ∈ range j, if (d' + 1) * d' + m ≤ 2 * t then
        ∑ k ∈ range (d' + 2), Pf m k (2 * t - (d' + 1) * d' - m) (d' + 1) else 0) % p := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.foldl_append, ih (by omega), sum_range_succ]
      simp only [List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel]
      split_ifs with hc
      · have h1 := hL (2 * t - (j + 1) * j - m) (j + 1) (j + 1) (by omega) (by omega) (by omega)
        have h2 := hL (2 * t - (j + 1) * j - m) (j + 1) j (by omega) (by omega) (by omega)
        rw [h1, h2, S_diag, mod_sub _ _ _ _ (by omega)]
      · simp
  exact key D le_rfl

/-! ### The whole run -/

theorem getD_take {α : Type} (l : List α) (n i : ℕ) (d : α) (h : i < n) : (l.take n).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

/-- The state after the weights below `M`. -/
def Inv (p M : ℕ) (st : List Layer × Array Nat) : Prop :=
  (∀ j, j < D → j < M → Good p (M - 1 - j) (st.1.getD j #[])) ∧
    ∀ t, t ≤ W / 2 → st.2.getD t 0 = (∑ m ∈ range M, cspec m t) % p

theorem inv_step {p M : ℕ} {st : List Layer × Array Nat} (hp : 1 < p) (hM : M ≤ W) (h : Inv p M st) :
    Inv p (M + 1) (step p st M) := by
  obtain ⟨h1, h2⟩ := h
  have hL : Good p M (layer p M st.1.toArray) := layer_good hp hM fun k hk1 hk2 hk3 => by
    rw [toArray_getD st.1]
    have := h1 (k - 1) (by omega) (by omega)
    rwa [show M - 1 - (k - 1) = M - k by omega] at this
  refine ⟨fun j hj hjM => ?_, fun t ht => ?_⟩
  · unfold step
    simp only
    rw [getD_take _ _ _ _ hj]
    cases j with
    | zero => simpa using hL
    | succ j =>
      rw [List.getD_cons_succ]
      have := h1 j (by omega) (by omega)
      rwa [show M + 1 - 1 - (j + 1) = M - 1 - j by omega]
  · unfold step
    simp only
    rw [toArray_getD ((List.range (W / 2 + 1)).map _), getD_map_range, if_pos (by omega), h2 t ht,
      contrib_eq hp hL (by unfold W at ht ⊢; omega), sum_range_succ, ← Nat.add_mod]

theorem inv_run (p : ℕ) (hp : 1 < p) : ∀ M, M ≤ W + 1 →
    Inv p M ((List.range M).foldl (step p) ([], (List.replicate (W / 2 + 1) 0).toArray)) := by
  intro M
  induction M with
  | zero =>
    intro _
    refine ⟨fun j _ hj => absurd hj (Nat.not_lt_zero _), fun t ht => ?_⟩
    simp only [List.range_zero, List.foldl_nil]
    rw [toArray_getD (List.replicate _ _), List.getD_replicate]
    · simp
    · omega
  | succ M ih =>
    intro hM
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact inv_step hp (by omega) (ih (by omega))

theorem run_eq (p : ℕ) (hp : 1 < p) (t : ℕ) (ht : t ≤ W / 2) :
    (run p).getD t 0 = (∑ m ∈ range (W + 1), cspec m t) % p :=
  (inv_run p hp (W + 1) le_rfl).2 t ht

/-! ### The program counts the graphical partitions -/

theorem sum_J (t : ℕ) (ht : 2 * t ≤ W) :
    ∑ x ∈ Durfee.J (2 * t), Pf x.1 x.2.2 (2 * t - (x.2.1 + 1) * x.2.1 - x.1) (x.2.1 + 1) =
      ∑ m ∈ range (W + 1), cspec m t := by
  rw [Durfee.J, sum_filter, sum_product]
  rw [← sum_subset (range_subset_range.2 (show 2 * t + 1 ≤ W + 1 by omega))]
  · refine sum_congr rfl fun m _ => ?_
    rw [sum_product, cspec]
    refine sum_congr rfl fun d hd => ?_
    have hd := mem_range.1 hd
    split_ifs with hc
    · rw [← sum_filter]
      have : (range 42).filter (fun k => (d + 1) * d + m ≤ 2 * t ∧ k ≤ d + 1) = range (d + 2) := by
        ext k; simp only [mem_filter, mem_range]; omega
      simp only
      rw [this]
    · refine sum_eq_zero fun k _ => ?_
      simp only
      rw [if_neg (by omega)]
  · intro m _ hm
    have hm : ¬ m < 2 * t + 1 := fun h => hm (mem_range.2 h)
    rw [cspec]
    refine sum_eq_zero fun d _ => ?_
    rw [if_neg (by omega)]

theorem run_eq_g (p : ℕ) (hp : 1 < p) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 860) : (run p).getD t 0 = g t % p := by
  rw [run_eq p hp t (by unfold W; omega), g_eq, Durfee.card_nwl (2 * t) (by omega) (by omega),
    sum_J t (by unfold W; omega)]

end GraphicalPartitionsFormula.Kohnert
