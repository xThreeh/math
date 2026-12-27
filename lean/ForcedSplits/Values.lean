import ForcedSplits.Small
import ForcedSplits.Table
import ConnectedGraphicalPartitions.Values

/-!
# The values of the table

`search` tries every way to take some copies of each value of a list to a first list and the others to a second
(`search_sound`, `search_complete`). With `exists_small_split`, a graphical partition is forcibly connected exactly
when `forced` accepts it (`forced_iff`), so `count n` is the number of forcibly connected graphical partitions of `2n`
for `n ≥ 1` (`card_eq_count`). If the program `check 40` returns `true`, the table of the paper is right for
`1 ≤ n ≤ 40` (`values`). The compiled program `partition_values` runs `check 40`.
-/

open Finset

namespace ForcedSplits

/-! ### The search -/

theorem length_filter_add_count (v : ℕ) (l : List ℕ) : (l.filter (· != v)).length + l.count v = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : x = v
    · subst h; simp [List.filter_cons, List.count_cons]; omega
    · simp [List.filter_cons, List.count_cons, h]; omega

theorem perm_replicate_filter (v : ℕ) (l : List ℕ) :
    (List.replicate (l.count v) v ++ l.filter (· != v)).Perm l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : x = v
    · subst h
      simpa [List.count_cons, List.filter_cons, List.replicate_succ] using ih
    · have hc : List.count v (x :: l) = List.count v l := by simp [List.count_cons, h]
      have hf : (x :: l).filter (· != v) = x :: l.filter (· != v) := by simp [List.filter_cons, h]
      rw [hc, hf]
      exact List.perm_middle.trans (ih.cons x)

theorem filter_cons_self (v : ℕ) (r : List ℕ) : (v :: r).filter (· != v) = r.filter (· != v) := by
  simp [List.filter_cons]

theorem search_sound (test : List ℕ → List ℕ → Bool) (t : ℕ) : ∀ (f : ℕ) (l a b : List ℕ),
    search test t f l a b = true → ∃ a2 b2 : List ℕ, (a2 : Multiset ℕ) + b2 = l ∧ test (a ++ a2) (b ++ b2) = true := by
  intro f
  induction f with
  | zero =>
    intro l a b h
    cases l with
    | nil => exact ⟨[], [], by simp, by simpa [search] using h⟩
    | cons v r => simp [search] at h
  | succ f ih =>
    intro l a b h
    cases l with
    | nil => exact ⟨[], [], by simp, by simpa [search] using h⟩
    | cons v r =>
      simp only [search, List.any_eq_true, List.mem_range] at h
      obtain ⟨j, hj, h⟩ := h
      obtain ⟨a3, b3, hm, ht⟩ := ih _ _ _ h
      have hjc : j ≤ (v :: r).count v := by split_ifs at hj <;> omega
      refine ⟨List.replicate j v ++ a3, List.replicate ((v :: r).count v - j) v ++ b3, ?_,
        by simpa [List.append_assoc] using ht⟩
      have hp := perm_replicate_filter v (v :: r)
      rw [filter_cons_self] at hp
      rw [← Multiset.coe_eq_coe.2 hp, ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, ← hm,
        Multiset.coe_replicate, Multiset.coe_replicate, Multiset.coe_replicate]
      rw [add_add_add_comm, ← Multiset.replicate_add, Nat.add_sub_cancel' hjc]

theorem search_complete (test : List ℕ → List ℕ → Bool)
    (htest : ∀ a a' b b', a.Perm a' → b.Perm b' → test a b = test a' b') (t : ℕ) :
    ∀ (f : ℕ) (l a b a2 b2 : List ℕ), l.length ≤ f → (a2 : Multiset ℕ) + b2 = l → (∀ x ∈ a2, x < t) →
      a.length + a2.length ≤ t → test (a ++ a2) (b ++ b2) = true → search test t f l a b = true := by
  have base : ∀ (f : ℕ) (a b a2 b2 : List ℕ), (a2 : Multiset ℕ) + b2 = ([] : List ℕ) →
      test (a ++ a2) (b ++ b2) = true → search test t f [] a b = true := by
    intro f a b a2 b2 hm ht
    obtain ⟨h1, h2⟩ := add_eq_zero.1 hm
    rw [Multiset.coe_eq_zero] at h1 h2
    subst h1 h2
    cases f <;> simpa [search] using ht
  intro f
  induction f with
  | zero =>
    intro l a b a2 b2 hl hm _ _ ht
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact base 0 a b a2 b2 hm ht
  | succ f ih =>
    intro l a b a2 b2 hl hm ha hlen ht
    cases l with
    | nil => exact base _ a b a2 b2 hm ht
    | cons v r =>
      have hperm : (a2 ++ b2).Perm (v :: r) := by
        rw [← Multiset.coe_eq_coe, ← Multiset.coe_add]; exact hm
      have h1 : a2.count v + b2.count v = (v :: r).count v := by
        rw [← List.count_append]; exact hperm.count_eq v
      simp only [search, List.any_eq_true, List.mem_range]
      refine ⟨a2.count v, ?_, ?_⟩
      · split_ifs with hv
        · have : a2.count v ≤ a2.length := List.count_le_length
          omega
        · have : a2.count v = 0 := List.count_eq_zero.2 fun hm => hv (ha v hm)
          omega
      · apply ih (r.filter (· != v)) _ _ (a2.filter (· != v)) (b2.filter (· != v))
        · have := List.length_filter_le (· != v) r
          simp at hl
          omega
        · rw [Multiset.coe_add, Multiset.coe_eq_coe, ← List.filter_append]
          have := hperm.filter (· != v)
          rwa [filter_cons_self] at this
        · intro x hx
          exact ha x (List.mem_of_mem_filter hx)
        · have := length_filter_add_count v a2
          simp only [List.length_append, List.length_replicate]
          omega
        · rw [htest _ (a ++ a2) _ (b ++ b2)]
          · exact ht
          · rw [List.append_assoc]
            exact (perm_replicate_filter v a2).append_left a
          · rw [List.append_assoc, show (v :: r).count v - a2.count v = b2.count v by omega]
            exact (perm_replicate_filter v b2).append_left b

/-! ### The test of Erdős and Gallai -/

theorem graphical_iff_part {N : ℕ} (p : Nat.Partition N) :
    Graphical p.parts ↔ ConnectedGraphicalPartitions.Graphical p := by
  constructor
  · rintro ⟨k, G, hG⟩
    have hk : k = p.parts.card := by rw [← hG, degs, Multiset.card_map]; simp
    subst hk
    exact ⟨G, hG⟩
  · rintro ⟨G, hG⟩
    exact ⟨_, G, hG⟩

theorem mergeSort_eq (w : List ℕ) :
    (w.mergeSort fun x y => decide (x ≥ y)) = Multiset.sort (w : Multiset ℕ) (· ≥ ·) :=
  (Multiset.coe_sort w _).symm

theorem graphical_list (w : List ℕ) (hw : ∀ x ∈ w, 0 < x) :
    graphical w = true ↔ Graphical (w : Multiset ℕ) := by
  let p : Nat.Partition w.sum := ⟨w, fun h => hw _ h, by simp⟩
  have ht : PartitionLists.toList p = w.mergeSort fun x y => decide (x ≥ y) := (mergeSort_eq w).symm
  rw [graphical, PartitionLists.total_eq, Bool.and_eq_true, beq_iff_eq, ← ht, ← ConnectedGraphicalPartitions.erdosGallai_iff]
  change _ ↔ Graphical p.parts
  rw [graphical_iff_part]
  constructor
  · rintro ⟨he, h⟩
    exact (ConnectedGraphicalPartitions.graphical_iff_erdosGallai p (Nat.even_iff.2 he)).2 h
  · intro h
    have he : Even w.sum := by
      obtain ⟨G, hG⟩ := h
      have := ConnectedGraphicalPartitions.sum_degs G
      rw [hG] at this
      change (w : Multiset ℕ).sum = _ at this
      rw [Multiset.sum_coe] at this
      exact ⟨_, this.trans (two_mul _)⟩
    exact ⟨Nat.even_iff.1 he, (ConnectedGraphicalPartitions.graphical_iff_erdosGallai p he).1 h⟩

theorem graphical_perm {w w' : List ℕ} (h : w.Perm w') : graphical w = graphical w' := by
  rw [graphical, graphical, PartitionLists.total_eq, PartitionLists.total_eq, mergeSort_eq, mergeSort_eq, h.sum_eq, Multiset.coe_eq_coe.2 h]

/-! ### Forcibly connected partitions -/

theorem forced_iff {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (2 * n)) :
    (Graphical p.parts ∧ ForciblyConnected p.parts) ↔ forced (PartitionLists.toList p) = true := by
  set l := PartitionLists.toList p with hl
  have hs : (l : Multiset ℕ) = p.parts := PartitionLists.coe_toList p
  have hpos : ∀ x ∈ l, 0 < x := fun x hx => ((PartitionLists.isPart_toList p).2.1 x hx).1
  have hsum : l.sum = 2 * n := (PartitionLists.isPart_toList p).2.2
  have h0 : 0 ∉ p.parts := fun h => by rw [← hs, Multiset.mem_coe] at h; exact absurd (hpos 0 h) (lt_irrefl 0)
  obtain ⟨x, r, hxr⟩ : ∃ x r, l = x :: r := by
    cases hc : l with
    | nil => rw [hc] at hsum; simp at hsum; omega
    | cons x r => exact ⟨x, r, rfl⟩
  have hm : l.headD 0 ∈ p.parts := by rw [← hs, hxr]; simp
  have hne : p.parts ≠ 0 := fun h => by rw [h] at hm; simp at hm
  have hcard : l.length = p.parts.card := by rw [← hs, Multiset.coe_card]
  set m := l.headD 0
  set test : List ℕ → List ℕ → Bool := fun a b => decide (2 ≤ a.length) && decide (a.length + m + 1 ≤ l.length) &&
    graphical a && graphical b with htest_def
  have htest : ∀ a a' b b', a.Perm a' → b.Perm b' → test a b = test a' b' := by
    intro a a' b b' ha hb
    simp only [htest_def, ha.length_eq, graphical_perm ha, graphical_perm hb]
  have hforced : forced l = (graphical l && !search test (l.length - m - 1) l.length l [] []) := rfl
  rw [hforced, Bool.and_eq_true, graphical_list l hpos, hs, Bool.not_eq_true']
  refine and_congr_right fun _ => ?_
  constructor
  · intro hfc
    by_contra hsearch
    rw [Bool.not_eq_false] at hsearch
    obtain ⟨a2, b2, hab, ht⟩ := search_sound test _ _ _ _ _ hsearch
    simp only [List.nil_append, htest_def, Bool.and_eq_true, decide_eq_true_iff] at ht
    obtain ⟨⟨⟨h2, hL⟩, ga⟩, gb⟩ := ht
    have hla : (a2 ++ b2).length = l.length := by
      rw [← Multiset.coe_card, ← Multiset.coe_add, hab, Multiset.coe_card]
    have pa : ∀ y ∈ a2, 0 < y := fun y hy =>
      hpos y (by rw [← Multiset.mem_coe, ← hab]; exact Multiset.mem_add.2 (Or.inl hy))
    have pb : ∀ y ∈ b2, 0 < y := fun y hy =>
      hpos y (by rw [← Multiset.mem_coe, ← hab]; exact Multiset.mem_add.2 (Or.inr hy))
    rw [graphical_list a2 pa] at ga
    rw [graphical_list b2 pb] at gb
    rw [forciblyConnected_iff hne] at hfc
    refine hfc ⟨a2, b2, ?_, ?_, by rw [hab, hs], ga, gb⟩
    · intro h; rw [Multiset.coe_eq_zero] at h; subst h; simp at h2
    · intro h; rw [Multiset.coe_eq_zero] at h; subst h; simp at hla; omega
  · intro hsearch
    by_contra hfc
    obtain ⟨a, b, -, hab, ga, gb, h2, hL⟩ := exists_small_split h0 hm hfc
    have hmem : ∀ y ∈ a.toList, y ∈ p.parts := fun y hy => by
      rw [Multiset.mem_toList] at hy; rw [← hab]; exact Multiset.mem_add.2 (Or.inl hy)
    have hmemb : ∀ y ∈ b.toList, y ∈ p.parts := fun y hy => by
      rw [Multiset.mem_toList] at hy; rw [← hab]; exact Multiset.mem_add.2 (Or.inr hy)
    have pa : ∀ y ∈ a.toList, 0 < y := fun y hy => Nat.pos_of_ne_zero fun h => h0 (h ▸ hmem y hy)
    have pb : ∀ y ∈ b.toList, 0 < y := fun y hy => Nat.pos_of_ne_zero fun h => h0 (h ▸ hmemb y hy)
    have := search_complete test htest (l.length - m - 1) l.length l [] [] a.toList b.toList le_rfl
      (by rw [Multiset.coe_toList, Multiset.coe_toList, hab, hs]) (fun y hy => by
        have := card_of_mem ga (Multiset.mem_toList.1 hy)
        omega)
      (by simp only [List.length_nil, Multiset.length_toList]; omega)
      (by
        simp only [List.nil_append, htest_def, Bool.and_eq_true, decide_eq_true_iff, Multiset.length_toList]
        refine ⟨⟨⟨h2, by omega⟩, ?_⟩, ?_⟩
        · rw [graphical_list _ pa, Multiset.coe_toList]; exact ga
        · rw [graphical_list _ pb, Multiset.coe_toList]; exact gb)
    rw [this] at hsearch
    exact Bool.noConfusion hsearch

open Classical in
/-- The number of forcibly connected graphical partitions of `2n` is `count n`, for `n ≥ 1`. -/
theorem card_eq_count {n : ℕ} (hn : 1 ≤ n) :
    (univ.filter fun p : Nat.Partition (2 * n) => Graphical p.parts ∧ ForciblyConnected p.parts).card = count n := by
  rw [count]
  exact PartitionLists.card_filter _ _ (forced_iff hn)

open Classical in
/-- **The table.** If `check 40` returns `true`, the number of forcibly connected graphical partitions of `2n` is the
value of the table for `1 ≤ n ≤ 40`. -/
theorem values (h : check 40 = true) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 40) :
    (univ.filter fun p : Nat.Partition (2 * n) => Graphical p.parts ∧ ForciblyConnected p.parts).card =
      table.getD n 0 := by
  rw [card_eq_count h1]
  rw [check, List.all_eq_true] at h
  have := h (n - 1) (by simp; omega)
  rw [show n - 1 + 1 = n by omega] at this
  exact beq_iff_eq.1 this

end ForcedSplits
