import PartitionLists.Program
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The program `count` counts partitions

`gen m t` is the list of the partitions of `m` with parts at most `t`, largest first. It has no repetitions and
contains each such partition (`mem_gen`, `nodup_gen`). The program `cnt` counts the members of `gen` that a test
accepts (`cnt_eq`). With the list `toList p` of the parts of `p`, largest first, the number of partitions of `N`
that satisfy a property is `count Q N` for a test `Q` of that property on lists (`card_filter`).
-/

open Finset

namespace PartitionLists

/-- The partitions of `m` with parts at most `t`, as lists with the largest part first. -/
def gen (m t : ℕ) : List (List ℕ) :=
  match m with
  | 0 => [[]]
  | m + 1 => (List.range (min (m + 1) t)).flatMap fun i => (gen (m - i) (i + 1)).map ((i + 1) :: ·)
termination_by m
decreasing_by omega

/-- A partition as a list: largest first, positive parts. -/
def IsPart (t m : ℕ) (l : List ℕ) : Prop := l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x ∧ x ≤ t) ∧ l.sum = m

theorem mem_gen (m : ℕ) : ∀ (t : ℕ) (l : List ℕ), l ∈ gen m t ↔ IsPart t m l := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro t l
  cases m with
  | zero =>
    rw [gen]
    simp only [List.mem_singleton, IsPart]
    constructor
    · rintro rfl; simp
    · rintro ⟨-, hp, hs⟩
      cases l with
      | nil => rfl
      | cons a r =>
        have := (hp a (by simp)).1
        simp at hs; omega
  | succ m =>
    rw [gen]
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨i, hi, r, hr, rfl⟩
      rw [ih (m - i) (by omega)] at hr
      obtain ⟨h1, h2, h3⟩ := hr
      refine ⟨?_, ?_, ?_⟩
      · exact List.Pairwise.cons (fun x hx => (h2 x hx).2) h1
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := h2 x hx; omega
      · simp [h3]; omega
    · rintro ⟨h1, h2, h3⟩
      cases l with
      | nil => simp at h3
      | cons a r =>
        have ha := h2 a (by simp)
        have hs : a + r.sum = m + 1 := by simpa using h3
        refine ⟨a - 1, by omega, r, ?_, by congr 1; omega⟩
        rw [ih (m - (a - 1)) (by omega)]
        refine ⟨(List.pairwise_cons.1 h1).2, fun x hx => ?_, by omega⟩
        have := h2 x (List.mem_cons_of_mem a hx)
        have := (List.pairwise_cons.1 h1).1 x hx
        omega

theorem nodup_gen (m : ℕ) : ∀ t, (gen m t).Nodup := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro t
  cases m with
  | zero => rw [gen]; simp
  | succ m =>
    rw [gen]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (ih (m - i) (by omega) _).map (fun a b h => by simpa using h), ?_⟩
    refine (List.nodup_range).imp fun {i j} hij => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x hx hy
    simp only [List.mem_map] at hx hy
    obtain ⟨r, -, rfl⟩ := hx
    obtain ⟨s, -, hs⟩ := hy
    simp at hs
    omega

theorem sumBelow_eq (f : ℕ → ℕ) (k : ℕ) : sumBelow f k = ((List.range k).map f).sum := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumBelow, ih, List.range_succ]; simp

theorem cnt_eq (P : List ℕ → Bool) (m : ℕ) :
    ∀ (acc : List ℕ) (t : ℕ), cnt P acc m t = (gen m t).countP fun r => P (acc.reverse ++ r) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro acc t
  cases m with
  | zero => rw [cnt, gen]; simp [List.countP_cons]
  | succ m =>
    rw [cnt, gen, sumBelow_eq, List.countP_flatMap]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [ih (m - i) (by simp at hi; omega), Function.comp, List.countP_map]
    congr 1
    funext r
    simp

/-- The parts of `p`, largest first. -/
def toList {N : ℕ} (p : Nat.Partition N) : List ℕ := p.parts.sort (· ≥ ·)

theorem coe_toList {N : ℕ} (p : Nat.Partition N) : (toList p : Multiset ℕ) = p.parts := Multiset.sort_eq _ _

theorem isPart_toList {N : ℕ} (p : Nat.Partition N) : IsPart N N (toList p) := by
  refine ⟨Multiset.pairwise_sort _ _, fun x hx => ?_, ?_⟩
  · rw [toList, Multiset.mem_sort] at hx
    refine ⟨p.parts_pos hx, ?_⟩
    rw [← p.parts_sum]
    exact Multiset.le_sum_of_mem hx
  · rw [← Multiset.sum_coe, coe_toList, p.parts_sum]

theorem toList_injective {N : ℕ} : Function.Injective (toList (N := N)) := by
  intro p q h
  apply Nat.Partition.ext
  rw [← coe_toList p, ← coe_toList q, h]

/-- The partition with the parts of a list. -/
def ofList {N : ℕ} (l : List ℕ) (h : IsPart N N l) : Nat.Partition N where
  parts := l
  parts_pos := fun hi => (h.2.1 _ hi).1
  parts_sum := h.2.2

theorem toList_ofList {N : ℕ} (l : List ℕ) (h : IsPart N N l) : toList (ofList l h) = l := by
  rw [toList, ofList, Multiset.coe_sort]
  exact List.mergeSort_eq_self (· ≥ ·) h.1

/-- The number of partitions of `N` with a property is what `count` gives for a test of the property on lists. -/
theorem card_filter {N : ℕ} (P : Nat.Partition N → Prop) [DecidablePred P] (Q : List ℕ → Bool)
    (h : ∀ p, P p ↔ Q (toList p) = true) : (univ.filter P).card = count Q N := by
  rw [count, cnt_eq, List.countP_eq_length_filter]
  simp only [List.reverse_nil, List.nil_append]
  rw [← List.toFinset_card_of_nodup ((nodup_gen N N).filter _),
    ← Finset.card_map ⟨toList, toList_injective⟩]
  congr 1
  ext l
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
    List.mem_toFinset, List.mem_filter, mem_gen]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨isPart_toList p, (h p).1 hp⟩
  · rintro ⟨hl, hq⟩
    refine ⟨ofList l hl, (h _).2 ?_, toList_ofList l hl⟩
    rwa [toList_ofList]

/-! ### Sums over the parts -/

theorem sum_range_getD (l : List ℕ) : ∀ k, k ≤ l.length → ∑ i ∈ range k, l.getD i 0 = (l.take k).sum := by
  induction l with
  | nil => intro k hk; simp at hk; subst hk; simp
  | cons a l ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ', List.take_succ_cons, List.sum_cons, add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [ih k (by simp at hk; omega)]

theorem sum_range_length (l : List ℕ) (f : ℕ → ℕ) : ∑ i ∈ range l.length, f (l.getD i 0) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]

theorem sum_Ico_getD (l : List ℕ) (k : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Ico k l.length, f (l.getD i 0) = ((l.drop k).map f).sum := by
  rw [Finset.sum_Ico_eq_sum_range, ← sum_range_length, List.length_drop]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem total_eq (l : List ℕ) : total l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [total, ih, List.sum_cons]

/-- The test `ineqs` says that the inequalities hold for each index from `1` to the number of parts. -/
theorem ineqs_iff (c : ℕ) (l : List ℕ) : ineqs c l = true ↔ ∀ k, 1 ≤ k → k ≤ l.length →
    ∑ i ∈ range k, l.getD i 0 ≤ k * (k - 1 + c) + ∑ i ∈ Ico k l.length, min (l.getD i 0) k := by
  rw [ineqs, List.all_eq_true]
  constructor
  · intro h k hk1 hk2
    have := h (k - 1) (by simp; omega)
    rw [ineq, decide_eq_true_iff, total_eq, total_eq] at this
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [sum_range_getD l _ hk2, sum_Ico_getD l _ (fun d => min d (j + 1))]
    simpa using this
  · intro h k hk
    rw [ineq, decide_eq_true_iff, total_eq, total_eq]
    have hk' : k < l.length := by simpa using hk
    have := h (k + 1) (by omega) (by omega)
    rw [sum_range_getD l _ (by omega), sum_Ico_getD l _ (fun d => min d (k + 1))] at this
    simpa using this

end PartitionLists
