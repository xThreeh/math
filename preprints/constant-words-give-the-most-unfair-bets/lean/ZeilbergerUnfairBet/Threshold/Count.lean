import ZeilbergerUnfairBet.Threshold.Tie
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The bias as a count of words, and its symmetries
-/

open Finset

namespace LittThreshold

/-- The number of times that `A` occurs in `w`. -/
def occ {q l n : ℕ} (A : Fin l → Fin q) (w : Fin n → Fin q) : ℕ :=
  #{i : Fin n | ∃ h : i.val + l ≤ n, ∀ j : Fin l, w ⟨i.val + j.val, by omega⟩ = A j}

/-- The probability that `A` wins less the probability that `B` wins, for a uniform word of length `n`. -/
noncomputable def bias {q l : ℕ} (n : ℕ) (A B : Fin l → Fin q) : ℝ :=
  ((#{w : Fin n → Fin q | occ B w < occ A w} : ℝ) - #{w : Fin n → Fin q | occ A w < occ B w}) / (q : ℝ) ^ n

theorem bias_swap {q l : ℕ} (n : ℕ) (A B : Fin l → Fin q) : bias n B A = -bias n A B := by
  unfold bias; ring

theorem occ_perm {q l n : ℕ} (σ : Equiv.Perm (Fin q)) (A : Fin l → Fin q) (w : Fin n → Fin q) : occ (σ ∘ A) (σ ∘ w) = occ A w := by
  simp [occ]

theorem bias_perm {q l : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin q)) (A B : Fin l → Fin q) : bias n (σ ∘ A) (σ ∘ B) = bias n A B := by
  have key : ∀ A B : Fin l → Fin q, #{w : Fin n → Fin q | occ (σ ∘ B) w < occ (σ ∘ A) w} = #{w : Fin n → Fin q | occ B w < occ A w} := by
    intro A B
    refine (card_equiv (Equiv.arrowCongr (Equiv.refl _) σ) fun w => ?_).symm
    have : (Equiv.arrowCongr (Equiv.refl (Fin n)) σ) w = σ ∘ w := rfl
    simp only [mem_filter, mem_univ, true_and, this, occ_perm]
  unfold bias; rw [key, key]

theorem occ_rev {q l n : ℕ} (hl : 0 < l) (A : Fin l → Fin q) (w : Fin n → Fin q) : occ (A ∘ Fin.rev) (w ∘ Fin.rev) = occ A w := by
  unfold occ
  refine card_nbij' (fun i => ⟨n - l - i.val, by have := i.2; omega⟩) (fun i => ⟨n - l - i.val, by have := i.2; omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    obtain ⟨h, hi⟩ := hi
    refine ⟨by omega, fun j => ?_⟩
    have := hi (Fin.rev j)
    simp only [Function.comp, Fin.rev_rev] at this
    rw [← this]; congr 1; ext; simp [Fin.val_rev]; omega
  · intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    obtain ⟨h, hi⟩ := hi
    refine ⟨by omega, fun j => ?_⟩
    have := hi (Fin.rev j)
    simp only [Function.comp]
    rw [← this]; congr 1; ext; simp [Fin.val_rev]; omega
  · intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
    obtain ⟨h, -⟩ := hi
    ext; simp only; omega
  · intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
    obtain ⟨h, -⟩ := hi
    ext; simp only; omega

theorem bias_rev {q l : ℕ} (hl : 0 < l) (n : ℕ) (A B : Fin l → Fin q) : bias n (A ∘ Fin.rev) (B ∘ Fin.rev) = bias n A B := by
  have key : ∀ A B : Fin l → Fin q, #{w : Fin n → Fin q | occ (B ∘ Fin.rev) w < occ (A ∘ Fin.rev) w} = #{w : Fin n → Fin q | occ B w < occ A w} := by
    intro A B
    refine (card_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)) fun w => ?_).symm
    have : (Equiv.arrowCongr (Fin.revPerm (n := n)) (Equiv.refl (Fin q))) w = w ∘ Fin.rev := rfl
    simp only [mem_filter, mem_univ, true_and, this, occ_rev hl]
  unfold bias; rw [key, key]

variable {q : ℕ} [NeZero q]

/-- A word with a zero in the rest of the places. -/
def ext0 {n : ℕ} (w : Fin n → Fin q) : ℕ → Fin q := fun i => if h : i < n then w ⟨i, h⟩ else 0

/-- `av` is the mean over the words. -/
theorem av_eq (n : ℕ) (f : (ℕ → Fin q) → ℂ) (hf : Dep n f) : av n f = ((q:ℂ)⁻¹) ^ n * ∑ w : Fin n → Fin q, f (ext0 w) := by
  induction n generalizing f with
  | zero =>
    simp only [av, pow_zero, one_mul]
    rw [Fintype.sum_unique]
    exact hf _ _ fun i hi => by omega
  | succ n ih =>
    rw [av, ih]
    · rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin q)).sum_comp, Fintype.sum_prod_type_right, pow_succ, mul_assoc, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun w _ => ?_
      congr 2
      refine sum_congr rfl fun a _ => hf _ _ fun i hi => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [Function.update_of_ne h.ne]
        simp only [ext0, h, hi, dif_pos]
        exact (Fin.snoc_castSucc (α := fun _ => Fin q) a w ⟨i, h⟩).symm
      · rw [Function.update_self]
        simp only [ext0, hi, dif_pos]
        exact (Fin.snoc_last (α := fun _ => Fin q) a w).symm
    · intro x y h
      simp only
      congr 1
      refine sum_congr rfl fun a _ => hf _ _ fun i hi => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · rw [Function.update_of_ne h'.ne, Function.update_of_ne h'.ne, h i h']
      · simp

/-- The occurrences in the first `n` letters. -/
def cnt (l : ℕ) (A : ℕ → Fin q) (n : ℕ) (x : ℕ → Fin q) : ℕ := #{i ∈ range n | i + l ≤ n ∧ ∀ j < l, x (i + j) = A j}

omit [NeZero q] in
theorem cnt_succ {l : ℕ} (hl : 0 < l) (A : ℕ → Fin q) (n : ℕ) (x : ℕ → Fin q) [Decidable (Ends l A x (n + 1))] :
    cnt l A (n + 1) x = cnt l A n x + if Ends l A x (n + 1) then 1 else 0 := by
  classical
  have h : ({i ∈ range (n + 1) | i + l ≤ n + 1 ∧ ∀ j < l, x (i + j) = A j} : Finset ℕ) =
      {i ∈ range n | i + l ≤ n ∧ ∀ j < l, x (i + j) = A j} ∪ (if Ends l A x (n + 1) then {n + 1 - l} else ∅) := by
    ext i
    simp only [mem_filter, mem_range, mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h4 : i + l ≤ n
      · exact Or.inl ⟨by omega, h4, h3⟩
      · right
        have h5 : i = n + 1 - l := by omega
        rw [if_pos ⟨by omega, fun j hj => by rw [← h5]; exact h3 j hj⟩, h5]; exact mem_singleton_self _
    · rintro (⟨h1, h2, h3⟩ | h1)
      · exact ⟨by omega, by omega, h3⟩
      · split_ifs at h1 with h4
        · rw [mem_singleton.1 h1]; exact ⟨by omega, by have := h4.1; omega, h4.2⟩
        · simp at h1
  unfold cnt
  rw [h, card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs with h4
    · rw [disjoint_singleton_right]; simp only [mem_filter, mem_range]; have := h4.1; omega
    · exact disjoint_empty_right _

omit [NeZero q] in
theorem score_eq {l : ℕ} (hl : 0 < l) (A B : ℕ → Fin q) (n : ℕ) (x : ℕ → Fin q) : score l A B n x = (cnt l A n x : ℤ) - cnt l B n x := by
  classical
  induction n with
  | zero => simp [score, cnt]
  | succ n ih =>
    rw [score, ih, cnt_succ hl, cnt_succ hl]; push_cast; ring

theorem occ_eq {l n : ℕ} (A : Fin l → Fin q) (w : Fin n → Fin q) : cnt l (ext0 A) n (ext0 w) = occ A w := by
  unfold cnt occ
  refine (card_bij (fun i _ => i.val) ?_ ?_ ?_).symm
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, mem_range] at hi ⊢
    obtain ⟨h, hi⟩ := hi
    refine ⟨i.2, h, fun j hj => ?_⟩
    simp only [ext0, hj, show i.val + j < n by omega, dif_pos]
    exact hi ⟨j, hj⟩
  · intro i _ j _ h; exact Fin.ext h
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨h1, h2, h3⟩ := hi
    refine ⟨⟨i, h1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨h2, fun j => ?_⟩
    have := h3 j.val j.2
    simpa only [ext0, j.2, show i + j.val < n by omega, dif_pos] using this

/-- The two forms of the bias. -/
theorem dlt_bias {l : ℕ} (hl : 0 < l) (A B : Fin l → Fin q) (n : ℕ) : dlt l (ext0 A) (ext0 B) n = (bias n A B : ℂ) := by
  classical
  have hd : ∀ A : ℕ → Fin q, Dep n (cnt l A n) := by
    intro A x y h
    unfold cnt
    congr 1
    refine filter_congr fun i _ => and_congr_right fun h1 => forall₂_congr fun j hj => ?_
    rw [h _ (by omega)]
  rw [dlt, av_eq]
  · have : ∀ w : Fin n → Fin q, ((Int.sign (score l (ext0 A) (ext0 B) n (ext0 w)) : ℤ) : ℂ) =
        (if occ B w < occ A w then 1 else 0) - (if occ A w < occ B w then 1 else 0) := by
      intro w
      rw [score_eq hl, occ_eq, occ_eq]
      rcases lt_trichotomy (occ A w) (occ B w) with h | h | h
      · rw [if_neg (by omega), if_pos h, Int.sign_eq_neg_one_of_neg (by omega)]; simp
      · rw [h]; simp
      · rw [if_pos h, if_neg (by omega), Int.sign_eq_one_of_pos (by omega)]; simp
    simp only [this, sum_sub_distrib, sum_boole]
    unfold bias; push_cast
    rw [inv_pow]; ring
  · intro x y h
    simp only [score_eq hl, hd _ x y h]

end LittThreshold
