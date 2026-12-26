import KimberlingHardCount.Rule

/-!
# Written numbers are passed over for ever

A count passes over `u` at step `t` when it goes from below `u` to above `u` although `u` is already written after that
step. If from some step on no count passes over a written number, then the numbers written satisfy an inequality
(`card_le_of_noPass`) which leaves exactly one new number per step (`one_new_of_noPass`). The run that starts from a
single 1 breaks the inequality, so there written numbers are passed over at infinitely many steps
(`passes_for_ever`).
-/

open Finset

namespace HardCount

variable {c : ℕ → ℕ →₀ ℕ}

/-- No count passes over a written number at step `t`. -/
def NoPass (c : ℕ → ℕ →₀ ℕ) (t : ℕ) : Prop :=
  ∀ v, ∀ u ∈ (c (t + 1)).support, c t v < u → c (t + 1) v ≤ u

theorem step_eq (h : ∀ t v, c (t + 1) v = step (c t) v) {t v : ℕ} (hv : v ∈ (c t).support) :
    c (t + 1) v = c t v + 1 + #{w ∈ (c t).support | c t w = v} := by
  rw [h, step, if_pos hv]

theorem mem_succ (h : ∀ t v, c (t + 1) v = step (c t) v) {t v : ℕ} (hv : v ∈ (c t).support) :
    v ∈ (c (t + 1)).support := by
  rw [Finsupp.mem_support_iff, step_eq h hv]
  omega

theorem mem_mono (h : ∀ t v, c (t + 1) v = step (c t) v) {s t : ℕ} (hst : s ≤ t) :
    (c s).support ⊆ (c t).support := by
  induction t, hst using Nat.le_induction with
  | base => exact subset_rfl
  | succ t _ ih => exact fun v hv => mem_succ h (ih hv)

theorem count_mem (h : ∀ t v, c (t + 1) v = step (c t) v) {t w : ℕ} (hw : w ∈ (c t).support) :
    c t w ∈ (c (t + 1)).support := by
  rw [Finsupp.mem_support_iff, h, step]
  have : 0 < #{x ∈ (c t).support | c t x = c t w} := card_pos.2 ⟨w, mem_filter.2 ⟨hw, rfl⟩⟩
  omega

theorem mem_succ_iff (h : ∀ t v, c (t + 1) v = step (c t) v) {t v : ℕ} (hv : v ∈ (c (t + 1)).support) :
    v ∈ (c t).support ∨ ∃ w ∈ (c t).support, c t w = v := by
  by_contra hn
  push Not at hn
  rw [Finsupp.mem_support_iff, h, step, if_neg hn.1, Finsupp.notMem_support_iff.1 hn.1,
    filter_eq_empty_iff.2 (fun w hw => hn.2 w hw)] at hv
  simp at hv

theorem lt_succ (h : ∀ t v, c (t + 1) v = step (c t) v) {t v : ℕ} (hv : v ∈ (c t).support) :
    c t v < c (t + 1) v := by
  rw [step_eq h hv]
  omega

/-- Counts are bounded by the time and by the number of larger counts, whatever is passed over. -/
theorem count_le (h : ∀ t v, c (t + 1) v = step (c t) v) {k : ℕ}
    (hk : ∀ v, c 0 v ≤ k + #{w ∈ (c 0).support | v < c 0 w}) (t v : ℕ) :
    c t v ≤ k + t + #{w ∈ (c t).support | v < c t w} := by
  induction t with
  | zero => simpa using hk v
  | succ t ih =>
    have h1 : #{w ∈ (c t).support | v < c t w} + #{w ∈ (c t).support | c t w = v} ≤
        #{w ∈ (c (t + 1)).support | v < c (t + 1) w} := by
      rw [← card_union_of_disjoint]
      · refine card_le_card fun w hw => ?_
        rw [mem_union, mem_filter, mem_filter] at hw
        rw [mem_filter]
        rcases hw with hw | hw
        · exact ⟨mem_succ h hw.1, hw.2.trans (lt_succ h hw.1)⟩
        · exact ⟨mem_succ h hw.1, hw.2 ▸ lt_succ h hw.1⟩
      · rw [disjoint_left]
        intro w hw hw'
        rw [mem_filter] at hw hw'
        omega
    have h2 : c (t + 1) v ≤ c t v + 1 + #{w ∈ (c t).support | c t w = v} := by
      rw [h, step]
      split_ifs <;> omega
    omega

/-- The largest count. -/
def top (c : ℕ → ℕ →₀ ℕ) (t : ℕ) : ℕ := (c t).support.sup (c t)

theorem le_top (t v : ℕ) : c t v ≤ top c t := by
  by_cases hv : v ∈ (c t).support
  · exact le_sup (f := c t) hv
  · rw [Finsupp.notMem_support_iff.1 hv]
    exact Nat.zero_le _

theorem top_le (h : ∀ t v, c (t + 1) v = step (c t) v) {k : ℕ}
    (hk : ∀ v, c 0 v ≤ k + #{w ∈ (c 0).support | v < c 0 w}) (t : ℕ) : top c t ≤ k + t + #(c t).support := by
  refine Finset.sup_le fun v _ => (count_le h hk t v).trans ?_
  have := card_filter_le (c t).support (fun w => v < c t w)
  omega

theorem exists_top (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v) (t : ℕ) :
    ∃ v ∈ (c t).support, c t v = top c t := by
  obtain ⟨v, hv, e⟩ := exists_mem_eq_sup _ (hne.mono (mem_mono h (Nat.zero_le t))) (c t)
  exact ⟨v, hv, e.symm⟩

theorem top_lt (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v) (t : ℕ) :
    top c t < top c (t + 1) := by
  obtain ⟨v, hv, e⟩ := exists_top hne h t
  exact e ▸ (lt_succ h hv).trans_le (le_top _ _)

theorem top_strictMono (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v) :
    StrictMono (top c) := strictMono_nat_of_lt_succ (top_lt hne h)

theorem top_mem (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v) (t : ℕ) :
    top c t ∈ (c (t + 1)).support := by
  obtain ⟨v, hv, e⟩ := exists_top hne h t
  exact e ▸ count_mem h hv

/-- If the largest count is larger than every written number, it stays so. -/
theorem mem_lt_top (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v)
    (hnew : ∀ u ∈ (c 0).support, u < top c 0) (t : ℕ) : ∀ u ∈ (c t).support, u < top c t := by
  induction t with
  | zero => exact hnew
  | succ t ih =>
    intro u hu
    refine lt_of_le_of_lt ?_ (top_lt hne h t)
    rcases mem_succ_iff h hu with hu | ⟨w, _, rfl⟩
    · exact (ih u hu).le
    · exact le_top _ _

theorem card_succ (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v)
    (hnew : ∀ u ∈ (c 0).support, u < top c 0) (t : ℕ) : #(c t).support + 1 ≤ #(c (t + 1)).support := by
  have hn : top c t ∉ (c t).support := fun hm => (mem_lt_top hne h hnew t _ hm).false
  rw [← card_insert_of_notMem hn]
  exact card_le_card (insert_subset (top_mem hne h t) (mem_mono h (Nat.le_succ t)))

theorem card_add (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v)
    (hnew : ∀ u ∈ (c 0).support, u < top c 0) (t : ℕ) : #(c 0).support + t ≤ #(c t).support := by
  induction t with
  | zero => simp
  | succ t ih => have := card_succ hne h hnew t; omega

/-- Under `NoPass`, whoever goes from at most `x` to above `x` has hit `x`. -/
theorem hits_le (h : ∀ t v, c (t + 1) v = step (c t) v) (hp : ∀ t, NoPass c t) {b x : ℕ} (hx0 : x ≠ 0)
    (hx : x ∈ (c (b + 1)).support) (n : ℕ) :
    n + #{w ∈ (c (b + 1 + n)).support | c b w ≤ x ∧ x < c (b + 1 + n) w} ≤ c (b + 1 + n) x := by
  have hit : ∀ t, x ∈ (c (t + 1)).support → ∀ w, c t w ≤ x → x < c (t + 1) w →
      w ∈ (c t).support ∧ c t w = x := by
    intro t ht w h1 h2
    have e : c t w = x := by
      by_contra hne
      exact absurd (hp t w x ht (lt_of_le_of_ne h1 hne)) (not_le.2 h2)
    exact ⟨Finsupp.mem_support_iff.2 (e ▸ hx0), e⟩
  induction n with
  | zero =>
    have h1 : #{w ∈ (c (b + 1)).support | c b w ≤ x ∧ x < c (b + 1) w} ≤ #{w ∈ (c b).support | c b w = x} := by
      refine card_le_card fun w hw => ?_
      rw [mem_filter] at hw ⊢
      exact hit b hx w hw.2.1 hw.2.2
    have h2 : #{w ∈ (c b).support | c b w = x} ≤ c (b + 1) x := by
      rw [h, step]
      omega
    simpa using h1.trans h2
  | succ n ih =>
    have hxt : x ∈ (c (b + 1 + n)).support := mem_mono h (by omega) hx
    have h1 : #{w ∈ (c (b + 1 + n + 1)).support | c b w ≤ x ∧ x < c (b + 1 + n + 1) w} ≤
        #{w ∈ (c (b + 1 + n)).support | c b w ≤ x ∧ x < c (b + 1 + n) w} +
        #{w ∈ (c (b + 1 + n)).support | c (b + 1 + n) w = x} := by
      refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
      rw [mem_filter] at hw
      rw [mem_union, mem_filter, mem_filter]
      by_cases hl : c (b + 1 + n) w ≤ x
      · exact Or.inr (hit _ (mem_succ h hxt) w hl hw.2.2)
      · exact Or.inl ⟨Finsupp.mem_support_iff.2 (by omega), hw.2.1, by omega⟩
    have h2 := step_eq h hxt
    have e : b + 1 + (n + 1) = b + 1 + n + 1 := by omega
    rw [e]
    omega

/-- The numbers up to `u` that are written some day. -/
noncomputable def upTo (c : ℕ → ℕ →₀ ℕ) (u : ℕ) : Finset ℕ := by
  classical exact {p ∈ range (u + 1) | ∃ t, p ∈ (c t).support}

theorem mem_upTo {u p : ℕ} : p ∈ upTo c u ↔ p ≤ u ∧ ∃ t, p ∈ (c t).support := by
  classical
  rw [upTo, mem_filter, mem_range, Nat.lt_succ_iff]

/-- A written number is above `x` after as many steps as there are numbers up to `x` that are written some day. -/
theorem old_above (h : ∀ t v, c (t + 1) v = step (c t) v) {t w : ℕ} (hw : w ∈ (c t).support) (x : ℕ) :
    x < c (t + #(upTo c x)) w := by
  have key : ∀ j, x < c (t + j) w ∨ j + 1 ≤ #{p ∈ upTo c x | p ≤ c (t + j) w} := by
    intro j
    induction j with
    | zero =>
      by_cases hl : x < c t w
      · exact Or.inl hl
      · refine Or.inr (card_pos.2 ⟨c t w, mem_filter.2 ⟨mem_upTo.2 ⟨by omega, _, count_mem h hw⟩, le_rfl⟩⟩)
    | succ j ih =>
      have hm : w ∈ (c (t + j)).support := mem_mono h (by omega) hw
      have hlt : c (t + j) w < c (t + (j + 1)) w := lt_succ h hm
      by_cases hl : x < c (t + (j + 1)) w
      · exact Or.inl hl
      · refine Or.inr ?_
        have ih := ih.resolve_left (by omega)
        have hnew : c (t + (j + 1)) w ∉ {p ∈ upTo c x | p ≤ c (t + j) w} := by
          rw [mem_filter]
          omega
        have : insert (c (t + (j + 1)) w) {p ∈ upTo c x | p ≤ c (t + j) w} ⊆
            {p ∈ upTo c x | p ≤ c (t + (j + 1)) w} := by
          intro p hp
          rw [mem_insert, mem_filter] at hp
          rw [mem_filter]
          rcases hp with rfl | hp
          · exact ⟨mem_upTo.2 ⟨by omega, _, count_mem h (mem_succ h hm)⟩, le_rfl⟩
          · exact ⟨hp.1, by omega⟩
        have := card_le_card this
        rw [card_insert_of_notMem hnew] at this
        omega
  rcases key #(upTo c x) with hk | hk
  · exact hk
  · have := card_filter_le (upTo c x) (fun p => p ≤ c (t + #(upTo c x)) w)
    omega

/-- Under `NoPass`, a number not yet written needs that many steps to go above `u`. -/
theorem young_below (hp : ∀ t, NoPass c t) (h : ∀ t v, c (t + 1) v = step (c t) v) {q u m : ℕ}
    (hq : ∀ p ∈ upTo c u, p ∈ (c (q + 1)).support) (h0 : ∀ p ∈ upTo c u, p ≠ 0) (hm : c q m = 0) :
    c (q + #(upTo c u)) m ≤ u := by
  have key : ∀ j ≤ #(upTo c u), c (q + j) m ≤ u ∧ #{p ∈ upTo c u | p ≤ c (q + j) m} ≤ j := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by simp [hm], ?_⟩
      rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro p hpu hle
      simp only [add_zero, hm] at hle
      exact h0 p hpu (by omega)
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hne : {p ∈ upTo c u | c (q + j) m < p}.Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro he
        rw [filter_eq_empty_iff] at he
        have : {p ∈ upTo c u | p ≤ c (q + j) m} = upTo c u :=
          filter_true_of_mem fun p hpu => not_lt.1 (he hpu)
        rw [this] at h2
        omega
      set n := {p ∈ upTo c u | c (q + j) m < p}.min' hne with hn
      have hnm := min'_mem _ hne
      rw [← hn, mem_filter] at hnm
      have hle : c (q + (j + 1)) m ≤ n :=
        hp (q + j) m n (mem_mono h (by omega) (hq n hnm.1)) hnm.2
      refine ⟨hle.trans (mem_upTo.1 hnm.1).1, ?_⟩
      have : {p ∈ upTo c u | p ≤ c (q + (j + 1)) m} ⊆ insert n {p ∈ upTo c u | p ≤ c (q + j) m} := by
        intro p hpp
        rw [mem_filter] at hpp
        rw [mem_insert, mem_filter]
        by_cases hl : p ≤ c (q + j) m
        · exact Or.inr ⟨hpp.1, hl⟩
        · have : n ≤ p := min'_le _ _ (mem_filter.2 ⟨hpp.1, not_le.1 hl⟩)
          exact Or.inl (by omega)
      exact (card_le_card this).trans ((card_insert_le _ _).trans (by omega))
  exact (key _ le_rfl).1

theorem zero_notMem (h : ∀ t v, c (t + 1) v = step (c t) v) (h0 : c 0 0 = 0) (t : ℕ) : 0 ∉ (c t).support := by
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    intro hm
    rcases mem_succ_iff h hm with hm | ⟨w, hw, e⟩
    · exact ih hm
    · exact Finsupp.mem_support_iff.1 hw e

/-- If no written number is ever passed over, the number of written numbers is at most `k`. -/
theorem card_le_of_noPass (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v) (h0 : c 0 0 = 0)
    (hnew : ∀ u ∈ (c 0).support, u < top c 0) {k : ℕ} (hk : ∀ v, c 0 v ≤ k + #{w ∈ (c 0).support | v < c 0 w})
    (hp : ∀ t, NoPass c t) : #(c 0).support ≤ k := by
  by_contra hlt
  push Not at hlt
  have hD := card_add hne h hnew
  have hz : ∀ u, ∀ p ∈ upTo c u, p ≠ 0 := by
    rintro u p hpu rfl
    obtain ⟨t, ht⟩ := (mem_upTo.1 hpu).2
    exact zero_notMem h h0 t ht
  set r := k + 1 with hr
  set u := top c r with hu
  set a := #(upTo c u) with ha
  -- the numbers up to `u` are all written at some step `q + 1`
  obtain ⟨q, hq⟩ : ∃ q, ∀ p ∈ upTo c u, p ∈ (c (q + 1)).support := by
    choose! f hf using fun p (hpu : p ∈ upTo c u) => (mem_upTo.1 hpu).2
    exact ⟨(upTo c u).sup f, fun p hpu => mem_mono h ((le_sup hpu).trans (Nat.le_succ _)) (hf p hpu)⟩
  have ha1 : #(c r).support + 1 ≤ a := by
    refine (card_succ hne h hnew r).trans (card_le_card fun p hpp => mem_upTo.2 ⟨?_, _, hpp⟩)
    exact Nat.lt_succ_iff.1 (by
      have := mem_lt_top hne h hnew (r + 1) p hpp
      rcases mem_succ_iff h hpp with hm | ⟨w, _, rfl⟩
      · exact (mem_lt_top hne h hnew r p hm).trans (Nat.lt_succ_self _)
      · exact Nat.lt_succ_of_le (le_top _ _))
  have hDr := hD r
  have hu1 : u ≤ k + r + #(c r).support := top_le h hk r
  have hM := top_le h hk q
  -- the largest count of step `q` is a new number, and it is hit few times in `a` steps
  have hm0 : c q (top c q) = 0 :=
    Finsupp.notMem_support_iff.1 fun hm => (mem_lt_top hne h hnew q _ hm).false
  have hup : c (q + a) (top c q) ≤ u := young_below hp h hq (hz u) hm0
  have hmem := top_mem hne h q
  have hlow := hits_le h hp (fun e => zero_notMem h h0 _ (e ▸ hmem)) hmem (a - 1)
  have ea : q + 1 + (a - 1) = q + a := by omega
  rw [ea] at hlow
  -- but the first numbers and the first largest counts have all hit it
  have hW : (c 0).support ∪ (range r).image (top c) ⊆
      {w ∈ (c (q + a)).support | c q w ≤ top c q ∧ top c q < c (q + a) w} := by
    intro w hw
    have hbig : top c q < c (q + a) w := by
      rw [mem_union, mem_image] at hw
      rcases hw with hw | ⟨i, hi, rfl⟩
      · have hwu : w ≤ u := ((hnew w hw).trans_le ((top_strictMono hne h).monotone (Nat.zero_le r))).le
        have hax : #(upTo c w) ≤ a := card_le_card fun p hpp =>
          mem_upTo.2 ⟨(mem_upTo.1 hpp).1.trans hwu, (mem_upTo.1 hpp).2⟩
        have h1 := hits_le h hp (b := 0) (fun e => zero_notMem h h0 0 (by subst e; exact hw)) (mem_succ h hw) (q + a - 1)
        have e1 : 0 + 1 + (q + a - 1) = q + a := by omega
        rw [e1] at h1
        have h2 : (c (q + a - #(upTo c w))).support ⊆ (c 0).support ∪
            {x ∈ (c (q + a)).support | c 0 x ≤ w ∧ w < c (q + a) x} := by
          intro x hx
          rw [mem_union, mem_filter]
          by_cases hx0 : x ∈ (c 0).support
          · exact Or.inl hx0
          · refine Or.inr ⟨mem_mono h (by omega) hx, by rw [Finsupp.notMem_support_iff.1 hx0]; omega, ?_⟩
            have := old_above h hx w
            rwa [Nat.sub_add_cancel (by omega)] at this
        have h3 := (card_le_card h2).trans (card_union_le _ _)
        have h4 := card_le_card (mem_mono h (show q ≤ q + a - #(upTo c w) by omega))
        omega
      · rw [mem_range] at hi
        have hiu : top c i < u := top_strictMono hne h hi
        have hax : #(upTo c (top c i)) + 1 ≤ a := by
          have hn : u ∉ upTo c (top c i) := fun hm => by have := (mem_upTo.1 hm).1; omega
          rw [← card_insert_of_notMem hn]
          refine card_le_card fun p hpp => ?_
          rw [mem_insert] at hpp
          rcases hpp with rfl | hpp
          · exact mem_upTo.2 ⟨le_rfl, _, top_mem hne h r⟩
          · exact mem_upTo.2 ⟨(mem_upTo.1 hpp).1.trans hiu.le, (mem_upTo.1 hpp).2⟩
        have hmi := top_mem hne h i
        have h1 := hits_le h hp (b := i) (fun e => zero_notMem h h0 _ (e ▸ hmi)) hmi (q + a - i - 1)
        have e1 : i + 1 + (q + a - i - 1) = q + a := by omega
        rw [e1] at h1
        have h2 : (c (q + a - #(upTo c (top c i)))).support ⊆
            {x ∈ (c (q + a)).support | c i x ≤ top c i ∧ top c i < c (q + a) x} := by
          intro x hx
          rw [mem_filter]
          refine ⟨mem_mono h (by omega) hx, le_top _ _, ?_⟩
          have := old_above h hx (top c i)
          rwa [Nat.sub_add_cancel (by omega)] at this
        have h3 := card_le_card h2
        have h4 := card_le_card (mem_mono h (show q + 1 ≤ q + a - #(upTo c (top c i)) by omega))
        have h5 := card_succ hne h hnew q
        omega
    exact mem_filter.2 ⟨Finsupp.mem_support_iff.2 (by omega), le_top _ _, hbig⟩
  have hcard := card_le_card hW
  rw [card_union_of_disjoint, card_image_of_injective _ (top_strictMono hne h).injective, card_range] at hcard
  · omega
  · rw [disjoint_left]
    intro w hw hw'
    rw [mem_image] at hw'
    obtain ⟨i, _, rfl⟩ := hw'
    have := hnew _ hw
    have := (top_strictMono hne h).monotone (Nat.zero_le i)
    omega

/-- The same from any step on: if no written number is passed over from step `s` on, at most `k + s` numbers are
written at step `s`. -/
theorem card_le_of_noPass_from (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v)
    (h0 : c 0 0 = 0) {k : ℕ} (hk : ∀ v, c 0 v ≤ k + #{w ∈ (c 0).support | v < c 0 w}) {s : ℕ}
    (hnew : ∀ u ∈ (c s).support, u < top c s) (hp : ∀ t ≥ s, NoPass c t) : #(c s).support ≤ k + s := by
  refine card_le_of_noPass (c := fun t => c (s + t)) (hne.mono (mem_mono h (Nat.zero_le s)))
    (fun t v => h (s + t) v) (Finsupp.notMem_support_iff.1 (zero_notMem h h0 s)) hnew (count_le h hk s)
    (fun t => hp (s + t) (Nat.le_add_right s t))

/-- If no written number is passed over any more, from some step on exactly one new number is written per step. -/
theorem one_new_of_noPass (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v) (h0 : c 0 0 = 0)
    (hnew : ∀ u ∈ (c 0).support, u < top c 0) (hp : ∃ s, ∀ t ≥ s, NoPass c t) :
    ∃ T, ∀ t ≥ T, #(c (t + 1)).support = #(c t).support + 1 := by
  obtain ⟨s, hp⟩ := hp
  have hk : ∀ v, c 0 v ≤ top c 0 + #{w ∈ (c 0).support | v < c 0 w} := fun v => (le_top 0 v).trans (by omega)
  have hb : ∀ t ≥ s, #(c t).support ≤ top c 0 + t := fun t ht =>
    card_le_of_noPass_from hne h h0 hk (mem_lt_top hne h hnew t) fun x hx => hp x (ht.trans hx)
  have hs := card_succ hne h hnew
  by_contra hcon
  push Not at hcon
  have grow : ∀ n, ∃ t ≥ s, t + n ≤ #(c t).support := by
    intro n
    induction n with
    | zero => exact ⟨s, le_rfl, by have := card_add hne h hnew s; omega⟩
    | succ n ih =>
      obtain ⟨t, ht, hn⟩ := ih
      obtain ⟨x, hx, hxne⟩ := hcon t
      have hm : ∀ y ≥ t, y + n ≤ #(c y).support := by
        intro y hy
        induction y, hy using Nat.le_induction with
        | base => exact hn
        | succ y _ iy => have := hs y; omega
      exact ⟨x + 1, by omega, by have := hm x hx; have := hs x; omega⟩
  obtain ⟨t, ht, hn⟩ := grow (top c 0 + 1)
  have := hb t ht
  omega

/-- A state read from a list: the count of `v` is the entry `v`, and 0 beyond the end. -/
theorem list_step (h : ∀ t v, c (t + 1) v = step (c t) v) {t : ℕ} {L L' : List ℕ} (hc : ∀ v, c t v = L.getD v 0)
    (hL : L.length ≤ 14) (hL' : L'.length ≤ 14) (hb : ∀ w ∈ range 14, L.getD w 0 < 14)
    (hs : ∀ v ∈ range 14, L'.getD v 0 = L.getD v 0 + (if L.getD v 0 ≠ 0 then 1 else 0) +
      #{w ∈ range 14 | L.getD w 0 ≠ 0 ∧ L.getD w 0 = v}) (v : ℕ) : c (t + 1) v = L'.getD v 0 := by
  have big : ∀ (K : List ℕ), K.length ≤ 14 → ∀ w, 14 ≤ w → K.getD w 0 = 0 := by
    intro K hK w hw
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  have e : #{w ∈ (c t).support | c t w = v} = #{w ∈ range 14 | L.getD w 0 ≠ 0 ∧ L.getD w 0 = v} := by
    congr 1
    ext w
    simp only [mem_filter, Finsupp.mem_support_iff, hc, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1, h2⟩
      by_contra hw
      exact h1 (big L hL w (by omega))
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, h2⟩
  rw [h, step, e]
  simp only [Finsupp.mem_support_iff, hc]
  by_cases hv : v < 14
  · exact (hs v (mem_range.2 hv)).symm
  · rw [big L hL v (by omega), big L' hL' v (by omega), filter_eq_empty_iff.2]
    · simp
    · rintro w hw ⟨_, h2⟩
      have := hb w hw
      omega

/-- From a single 1, eight different numbers are written after six steps. -/
theorem card_six (hc : c 0 = Finsupp.single 1 1) (h : ∀ t v, c (t + 1) v = step (c t) v) :
    #(c 6).support = 8 := by
  have c0 : ∀ v, c 0 v = [0, 1].getD v 0 := by
    intro v
    rw [hc, Finsupp.single_apply]
    rcases v with _ | _ | v <;> simp
  have c1 := list_step (L' := [0, 3]) h c0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have c2 := list_step (L' := [0, 4, 0, 1]) h c1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have c3 := list_step (L' := [0, 6, 0, 2, 1]) h c2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have c4 := list_step (L' := [0, 8, 1, 3, 2, 0, 1]) h c3 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel)
  have c5 := list_step (L' := [0, 11, 3, 5, 3, 0, 2, 0, 1]) h c4 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel)
  have c6 := list_step (L' := [0, 13, 5, 8, 4, 1, 3, 0, 2, 0, 0, 1]) h c5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have : (c 6).support = {1, 2, 3, 4, 5, 6, 8, 11} := by
    ext w
    rw [Finsupp.mem_support_iff, c6]
    by_cases hw : w < 12
    · interval_cases w <;> simp
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      simp only [mem_insert, mem_singleton, Option.getD_none, ne_eq, not_true_eq_false, false_iff]
      omega
  rw [this]
  rfl

/-- In a run that starts from a single 1, written numbers are passed over at infinitely many steps. -/
theorem passes_for_ever (hc : c 0 = Finsupp.single 1 1) (h : ∀ t v, c (t + 1) v = step (c t) v) (s : ℕ) :
    ∃ t ≥ s, ¬ NoPass c t := by
  by_contra hcon
  push Not at hcon
  have s0 : (c 0).support = {1} := by rw [hc]; exact Finsupp.support_single 1 one_ne_zero
  have hne : (c 0).support.Nonempty := by rw [s0]; exact singleton_nonempty 1
  have h0 : c 0 0 = 0 := by rw [hc]; simp
  have hk : ∀ v, c 0 v ≤ 1 + #{w ∈ (c 0).support | v < c 0 w} := by
    intro v
    rw [hc, Finsupp.single_apply]
    split_ifs <;> omega
  -- after the first step the largest count is larger than every written number
  have hne1 : (c (0 + 1)).support.Nonempty := hne.mono (mem_mono h (Nat.zero_le 1))
  have h1 : ∀ t v, c (t + 1 + 1) v = step (c (t + 1)) v := fun t v => h (t + 1) v
  have hnew1 : ∀ u ∈ (c (0 + 1)).support, u < top c (0 + 1) := by
    intro u hu
    have hu1 : u = 1 := by
      rcases mem_succ_iff h hu with hu | ⟨w, hw, rfl⟩
      · simpa [s0] using hu
      · rw [s0, mem_singleton] at hw
        rw [hw, hc, Finsupp.single_eq_same]
    have : top c 0 = 1 := by rw [top, s0, sup_singleton, hc, Finsupp.single_eq_same]
    have := top_lt hne h 0
    omega
  have hnew : ∀ t, ∀ u ∈ (c (t + 1)).support, u < top c (t + 1) :=
    mem_lt_top (c := fun t => c (t + 1)) hne1 h1 hnew1
  have hD := card_add (c := fun t => c (6 + t)) (hne.mono (mem_mono h (Nat.zero_le 6)))
    (fun t v => h (6 + t) v) (hnew 5) s
  have h6 := card_six hc h
  have hle := card_le_of_noPass_from hne h h0 hk (s := 6 + s)
    (by have := hnew (5 + s); rwa [show 5 + s + 1 = 6 + s by omega] at this)
    (fun t ht => hcon t (by omega))
  simp only [add_zero, h6] at hD
  omega

/-- Such a run exists. -/
theorem run_from_one_exists : ∃ c : ℕ → ℕ →₀ ℕ, c 0 = Finsupp.single 1 1 ∧ ∀ t v, c (t + 1) v = step (c t) v := by
  have fin : ∀ c : ℕ →₀ ℕ, ∀ v, step c v ≠ 0 → v ∈ c.support ∪ c.support.image c := by
    intro c v hv
    rw [mem_union, mem_image]
    by_contra hn
    push Not at hn
    rw [step, if_neg hn.1, Finsupp.notMem_support_iff.1 hn.1, filter_eq_empty_iff.2 (fun w hw => hn.2 w hw)] at hv
    simp at hv
  refine ⟨fun t => Nat.rec (Finsupp.single 1 1)
    (fun _ d => Finsupp.onFinset (d.support ∪ d.support.image d) (step d) (fin d)) t, rfl, fun t v => ?_⟩
  exact Finsupp.onFinset_apply

end HardCount

#print axioms HardCount.card_le_of_noPass
#print axioms HardCount.one_new_of_noPass
#print axioms HardCount.passes_for_ever
#print axioms HardCount.run_from_one_exists
