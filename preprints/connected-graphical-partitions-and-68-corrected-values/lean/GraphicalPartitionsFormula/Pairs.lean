import PartitionLists.Lists

/-!
# Pairs of column lists: the recurrence of Kohnert

A partition is written as the list of its columns, longest first. For two such lists `c` and `e`, `Cond c e`
says that from every column on, the columns of `e` have at most as many cells as those of `c`. `Pf m k n l` is the
number of pairs with `c` of weight `m` and first column `k`, `e` of weight `n` and first column `l`, and `Cond c e`
(`card_pairs`); it is computed by removing the first column of both.
-/

open Finset PartitionLists

set_option linter.unusedSimpArgs false

namespace GraphicalPartitionsFormula.Pairs

/-- From every position on, `e` has at most as many cells as `c`. -/
def Cond (c e : List ℕ) : Prop := ∀ s, (e.drop s).sum ≤ (c.drop s).sum

/-- The number of pairs, by removing the first column. -/
def Pf (m k n l : ℕ) : ℕ :=
  if hk : k = 0 then (if m = 0 ∧ n = 0 ∧ l = 0 then 1 else 0)
  else if h : n ≤ m ∧ k ≤ m ∧ l ≤ n then
    ∑ i ∈ range (k + 1), ∑ j ∈ range (l + 1), Pf (m - k) i (n - l) j
  else 0
termination_by m
decreasing_by omega

open Classical in
/-- The pairs counted by `Pf`. -/
noncomputable def pairs (m k n l : ℕ) : Finset (List ℕ × List ℕ) :=
  ((gen m m).toFinset ×ˢ (gen n n).toFinset).filter
    fun q => q.1.headD 0 = k ∧ q.2.headD 0 = l ∧ Cond q.1 q.2

theorem cond_cons {a b : ℕ} {c e : List ℕ} : Cond (a :: c) (b :: e) ↔ (b :: e).sum ≤ (a :: c).sum ∧ Cond c e := by
  constructor
  · intro h
    exact ⟨h 0, fun s => by simpa using h (s + 1)⟩
  · rintro ⟨h0, h⟩ s
    cases s with
    | zero => simpa using h0
    | succ s => simpa using h s

theorem cond_nil (c : List ℕ) : Cond c [] := fun s => by simp

theorem isPart_iff {m : ℕ} {l : List ℕ} : IsPart m m l ↔ l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = m := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun x hx => (h2 x hx).1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun x hx => ⟨h2 x hx, ?_⟩, h3⟩
    rw [← h3]
    exact List.le_sum_of_mem hx

theorem mem_gen' {m : ℕ} {l : List ℕ} : l ∈ gen m m ↔ l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = m := by
  rw [mem_gen, isPart_iff]

theorem eq_nil_of_sum {l : List ℕ} (h : ∀ x ∈ l, 0 < x) (hs : l.sum = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons a r =>
    have := h a (by simp)
    simp at hs
    omega

theorem eq_nil_of_head {l : List ℕ} (h : ∀ x ∈ l, 0 < x) (hs : l.headD 0 = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons a r =>
    have := h a (by simp)
    simp at hs
    omega

theorem le_head {l : List ℕ} (hp : l.Pairwise (· ≥ ·)) {x : ℕ} (hx : x ∈ l) : x ≤ l.headD 0 := by
  cases l with
  | nil => simp at hx
  | cons a r =>
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · exact List.rel_of_pairwise_cons hp hx

theorem pf_zero (m n l : ℕ) : Pf m 0 n l = if m = 0 ∧ n = 0 ∧ l = 0 then 1 else 0 := by
  rw [Pf]; simp

theorem pf_succ (m k n l : ℕ) : Pf m (k + 1) n l = if n ≤ m ∧ k + 1 ≤ m ∧ l ≤ n then
    ∑ i ∈ range (k + 2), ∑ j ∈ range (l + 1), Pf (m - (k + 1)) i (n - l) j else 0 := by
  rw [Pf]
  simp only [Nat.add_one_ne_zero, ↓reduceDIte]
  split_ifs <;> rfl

theorem card_pairs (m : ℕ) : ∀ k n l, (pairs m k n l).card = Pf m k n l := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k n l
  cases k with
  | zero =>
    rw [pf_zero]
    split_ifs with h
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [card_eq_one]
      refine ⟨([], []), ?_⟩
      ext ⟨c, e⟩
      simp only [pairs, mem_filter, mem_product, List.mem_toFinset, mem_gen', mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨-, hc, -⟩, ⟨-, he, -⟩⟩, h1, h2, -⟩
        exact ⟨eq_nil_of_head hc h1, eq_nil_of_head he h2⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨by simp, by simp⟩, rfl, rfl, cond_nil _⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      rintro ⟨c, e⟩ hq
      simp only [pairs, mem_filter, mem_product, List.mem_toFinset, mem_gen'] at hq
      obtain ⟨⟨⟨-, hc, hcs⟩, ⟨-, he, hes⟩⟩, h1, h2, h3⟩ := hq
      have hc0 := eq_nil_of_head hc h1
      subst hc0
      have := h3 0
      simp only [List.drop_zero, List.sum_nil, nonpos_iff_eq_zero] at this
      have he0 := eq_nil_of_sum he this
      subst he0
      simp at hcs hes h2
      exact h ⟨hcs.symm, hes.symm, h2.symm⟩
  | succ k =>
    rw [pf_succ]
    split_ifs with hc
    · have e1 : ∑ i ∈ range (k + 2), ∑ j ∈ range (l + 1), Pf (m - (k + 1)) i (n - l) j =
          ((range (k + 2) ×ˢ range (l + 1)).sigma fun ij => pairs (m - (k + 1)) ij.1 (n - l) ij.2).card := by
        rw [card_sigma, sum_product]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (ih _ (by omega) _ _ _).symm
      rw [e1]
      symm
      refine card_nbij' (fun q => ((k + 1) :: q.2.1, if l = 0 then q.2.2 else l :: q.2.2))
        (fun q => ⟨(q.1.tail.headD 0, q.2.tail.headD 0), (q.1.tail, q.2.tail)⟩) ?_ ?_ ?_ ?_
      · intro q hq
        rcases q with ⟨⟨i, j⟩, c, e⟩
        simp only [mem_coe, mem_sigma, mem_product, mem_range, pairs, mem_filter, mem_product, List.mem_toFinset, mem_gen'] at hq
        obtain ⟨⟨hi, hj⟩, ⟨⟨hcp, hcpos, hcs⟩, ⟨hep, hepos, hes⟩⟩, h1, h2, h3⟩ := hq
        show ((k + 1) :: c, if l = 0 then e else l :: e) ∈ pairs m (k + 1) n l
        simp only [pairs, mem_filter, mem_product, List.mem_toFinset, mem_gen']
        have hck : ∀ x ∈ c, x ≤ k + 1 := fun x hx => (le_head hcp hx).trans (by omega)
        refine ⟨⟨⟨List.Pairwise.cons (fun x hx => hck x hx) hcp, ?_, ?_⟩, ?_⟩, by simp, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact hcpos x hx
        · simp [hcs]; omega
        · split_ifs with hl
          · subst hl
            have : e = [] := eq_nil_of_head hepos (by omega)
            subst this
            simp at hes
            exact ⟨by simp, by simp, by simp; omega⟩
          · have hel : ∀ x ∈ e, x ≤ l := fun x hx => (le_head hep hx).trans (by omega)
            refine ⟨List.Pairwise.cons (fun x hx => hel x hx) hep, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.1 hx with rfl | hx
              · omega
              · exact hepos x hx
            · simp [hes]; omega
        · split_ifs with hl
          · subst hl; have : e = [] := eq_nil_of_head hepos (by omega)
            subst this; simp
          · simp
        · split_ifs with hl
          · subst hl; have : e = [] := eq_nil_of_head hepos (by omega)
            subst this; exact cond_nil _
          · rw [cond_cons]
            refine ⟨?_, h3⟩
            simp only [List.sum_cons]
            omega
      · intro q hq
        rcases q with ⟨c, e⟩
        simp only [mem_coe, pairs, mem_filter, mem_product, List.mem_toFinset, mem_gen'] at hq
        obtain ⟨⟨⟨hcp, hcpos, hcs⟩, ⟨hep, hepos, hes⟩⟩, h1, h2, h3⟩ := hq
        cases c with
        | nil => simp at h1
        | cons a c =>
        simp only [List.headD_cons] at h1
        subst h1
        show (⟨(((k + 1) :: c).tail.headD 0, e.tail.headD 0), (((k + 1) :: c).tail, e.tail)⟩ :
          (_ : ℕ × ℕ) × (List ℕ × List ℕ)) ∈ (range (k + 2) ×ˢ range (l + 1)).sigma
            fun ij => pairs (m - (k + 1)) ij.1 (n - l) ij.2
        simp only [mem_sigma, mem_product, mem_range, pairs, mem_filter, List.mem_toFinset, mem_gen', List.tail_cons]
        have hcp' := List.pairwise_cons.1 hcp
        refine ⟨⟨?_, ?_⟩, ⟨⟨hcp'.2, fun x hx => hcpos x (by simp [hx]), ?_⟩, ⟨hep.tail, ?_, ?_⟩⟩,
          by simp, by simp, ?_⟩
        · cases c with
          | nil => simp
          | cons b c => have := hcp'.1 b (by simp); simp; omega
        · cases e with
          | nil => simp
          | cons b e =>
            simp at h2
            have : ∀ x ∈ e, x ≤ b := fun x hx => List.rel_of_pairwise_cons hep hx
            cases e with
            | nil => simp
            | cons b' e => have := this b' (by simp); simp; omega
        · simp at hcs; omega
        · intro x hx; exact hepos x (List.mem_of_mem_tail hx)
        · cases e with
          | nil => simp at hes h2 ⊢; omega
          | cons b e => simp at hes h2 ⊢; omega
        · cases e with
          | nil => exact cond_nil _
          | cons b e => exact (cond_cons.1 h3).2
      · intro q hq
        rcases q with ⟨⟨i, j⟩, c, e⟩
        simp only [mem_coe, mem_sigma, mem_product, mem_range, pairs, mem_filter, mem_product, List.mem_toFinset, mem_gen'] at hq
        obtain ⟨⟨hi, hj⟩, ⟨⟨hcp, hcpos, hcs⟩, ⟨hep, hepos, hes⟩⟩, h1, h2, h3⟩ := hq
        split_ifs with hl
        · subst hl
          have : e = [] := eq_nil_of_head hepos (by omega)
          subst this
          simp only [List.headD_cons, List.tail_cons, List.headD_nil, List.tail_nil, Sigma.mk.injEq]
          have : j = 0 := by simpa using h2.symm
          subst this
          exact ⟨by rw [h1], heq_of_eq rfl⟩
        · simp only [List.headD_cons, List.tail_cons, Sigma.mk.injEq]
          exact ⟨by rw [h1, h2], heq_of_eq rfl⟩
      · intro q hq
        rcases q with ⟨c, e⟩
        simp only [mem_coe, pairs, mem_filter, mem_product, List.mem_toFinset, mem_gen'] at hq
        obtain ⟨⟨⟨hcp, hcpos, hcs⟩, ⟨hep, hepos, hes⟩⟩, h1, h2, h3⟩ := hq
        cases c with
        | nil => simp at h1
        | cons a c =>
        simp only [List.headD_cons] at h1
        subst h1
        simp only [List.tail_cons, Prod.mk.injEq, true_and]
        split_ifs with hl
        · subst hl
          exact (eq_nil_of_head hepos h2).symm ▸ rfl
        · cases e with
          | nil => simp at h2; omega
          | cons b e => simp at h2; subst h2; rfl
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      rintro ⟨c, e⟩ hq
      simp only [pairs, mem_filter, mem_product, List.mem_toFinset, mem_gen'] at hq
      obtain ⟨⟨⟨hcp, hcpos, hcs⟩, ⟨hep, hepos, hes⟩⟩, h1, h2, h3⟩ := hq
      apply hc
      have hn : n ≤ m := by have := h3 0; simpa [hcs, hes] using this
      refine ⟨hn, ?_, ?_⟩
      · cases c with
        | nil => simp at h1
        | cons a c => simp at h1 hcs; omega
      · cases e with
        | nil => simp at h2 hes; omega
        | cons b e => simp at h2 hes; omega

end GraphicalPartitionsFormula.Pairs
