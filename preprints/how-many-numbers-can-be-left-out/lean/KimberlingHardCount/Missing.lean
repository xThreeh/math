import KimberlingHardCount.Passing

/-!
# How many numbers "A Hard Count" can leave out

`c t v` is the number of times that `v` has been written after `t` steps. One step writes, for every number already
written, how many times it has been written. From a single 1, at most `t` positive integers below the largest count of
step `t` are unwritten at that step (`card_missing_le`), so at most `t` of them are never written (`card_never_le`).
If the largest count outgrows every multiple of the number of steps, the numbers never written have lower density zero
(`never_sparse`). The hypothesis of `never_sparse` is not proved here.


-/

open Finset

namespace HardCount

variable {c : ℕ → ℕ →₀ ℕ}

/-- After the first step the largest count is larger than every written number. -/
theorem written_lt_top (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v)
    (h1 : ∀ u ∈ (c 0).support, u ≤ top c 0) (t : ℕ) : ∀ u ∈ (c (t + 1)).support, u < top c (t + 1) := by
  induction t with
  | zero =>
    intro u hu
    refine lt_of_le_of_lt ?_ (top_lt hne h 0)
    rcases mem_succ_iff h hu with hu | ⟨w, _, rfl⟩
    · exact h1 u hu
    · exact le_top _ _
  | succ t ih =>
    intro u hu
    refine lt_of_le_of_lt ?_ (top_lt hne h (t + 1))
    rcases mem_succ_iff h hu with hu | ⟨w, _, rfl⟩
    · exact (ih u hu).le
    · exact le_top _ _

/-- The positive integers below the largest count that are still unwritten. -/
def missing (c : ℕ → ℕ →₀ ℕ) (t : ℕ) : Finset ℕ := Ico 1 (top c t) \ (c t).support

/-- Below the largest count, unwritten and written numbers add up. -/
theorem card_missing_add (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v) (h0 : c 0 0 = 0)
    (h1 : ∀ u ∈ (c 0).support, u ≤ top c 0) (t : ℕ) :
    #(missing c (t + 1)) + #(c (t + 1)).support + 1 = top c (t + 1) := by
  have hs : (c (t + 1)).support ⊆ Ico 1 (top c (t + 1)) := by
    intro u hu
    rw [mem_Ico]
    refine ⟨Nat.one_le_iff_ne_zero.2 ?_, written_lt_top hne h h1 t u hu⟩
    rintro rfl
    exact zero_notMem h h0 _ hu
  have e := card_sdiff_add_card_eq_card hs
  have hp := top_lt hne h t
  rw [Nat.card_Ico] at e
  unfold missing
  omega

/-- From a single 1, at most `t` integers below the largest count of step `t` are unwritten at that step. -/
theorem card_missing_le (hc : c 0 = Finsupp.single 1 1) (h : ∀ t v, c (t + 1) v = step (c t) v) (t : ℕ) :
    #(missing c t) ≤ t := by
  have s0 : (c 0).support = {1} := by rw [hc]; exact Finsupp.support_single 1 one_ne_zero
  have e0 : top c 0 = 1 := by unfold top; rw [s0, sup_singleton, hc]; simp
  cases t with
  | zero => simp [missing, e0]
  | succ t =>
    have hne : (c 0).support.Nonempty := by rw [s0]; exact singleton_nonempty 1
    have hk : ∀ v, c 0 v ≤ 1 + #{w ∈ (c 0).support | v < c 0 w} := fun v => (le_top 0 v).trans (by omega)
    have a := card_missing_add hne h (by rw [hc]; simp) (by rw [s0, e0]; simp) t
    have b := top_le h hk (t + 1)
    omega

open Classical in
/-- At most `t` integers below the largest count of step `t` are never written. -/
theorem card_never_le (hc : c 0 = Finsupp.single 1 1) (h : ∀ t v, c (t + 1) v = step (c t) v) (t : ℕ) :
    #{u ∈ Ico 1 (top c t) | ∀ s, u ∉ (c s).support} ≤ t := by
  refine (card_le_card fun u hu => ?_).trans (card_missing_le hc h t)
  rw [mem_filter] at hu
  exact mem_sdiff.2 ⟨hu.1, hu.2 t⟩

open Classical in
/-- If the largest count outgrows every multiple of the time, the numbers never written have lower density zero. -/
theorem never_sparse (hc : c 0 = Finsupp.single 1 1) (h : ∀ t v, c (t + 1) v = step (c t) v)
    (hfast : ∀ C, ∃ t, C * (t + 1) ≤ top c t) (C N : ℕ) :
    ∃ n ≥ N, C * #{u ∈ Icc 1 n | ∀ s, u ∉ (c s).support} ≤ n := by
  obtain ⟨t, ht⟩ := hfast (C + N + 1)
  have e : (C + N + 1) * (t + 1) = C * t + N * t + t + C + N + 1 := by ring
  have hI : Icc 1 (top c t - 1) = Ico 1 (top c t) := by
    ext u
    rw [mem_Icc, mem_Ico]
    omega
  refine ⟨top c t - 1, by omega, ?_⟩
  rw [hI]
  have := Nat.mul_le_mul_left C (card_never_le hc h t)
  omega

end HardCount

#print axioms HardCount.card_missing_le
#print axioms HardCount.card_never_le
#print axioms HardCount.never_sparse
