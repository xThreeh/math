import ForciblyConnectedOrder.LowerStep

/-!
# Counting multiplicities by volume

For a finite set `s` of `d` positive sizes, the number of families `(m_k)`, `k ∈ s`, with
`∑ k m_k ≤ x` lies between `x ^ d / (d! ∏ k)` and `(x + ∑ k) ^ d / (d! ∏ k)`.
-/

open Finset

namespace Forcibly

/-- The families supported in `s` with `∑ k m_k ≤ x`. -/
noncomputable def cnt (s : Finset ℕ) (x : ℕ) : Finset (ℕ →₀ ℕ) :=
  (s.finsupp fun _ => range (x + 1)).filter fun m => ∑ k ∈ s, k * m k ≤ x

theorem mem_cnt {s : Finset ℕ} (hs : ∀ k ∈ s, 1 ≤ k) {x : ℕ} {m : ℕ →₀ ℕ} :
    m ∈ cnt s x ↔ m.support ⊆ s ∧ ∑ k ∈ s, k * m k ≤ x := by
  rw [cnt, mem_filter, mem_finsupp_iff]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun k hk => ?_⟩, h.2⟩⟩
  have h1 : k * m k ≤ ∑ k ∈ s, k * m k :=
    single_le_sum (f := fun k => k * m k) (fun _ _ => Nat.zero_le _) hk
  have h2 : m k ≤ k * m k := Nat.le_mul_of_pos_left _ (hs k hk)
  exact mem_range.2 (by have := h.2; omega)

theorem card_cnt_insert {s : Finset ℕ} (hs : ∀ k ∈ s, 1 ≤ k) {a : ℕ} (ha : 1 ≤ a) (has : a ∉ s)
    (x : ℕ) : (cnt (insert a s) x).card = ∑ r ∈ range (x / a + 1), (cnt s (x - a * r)).card := by
  have hs' : ∀ k ∈ insert a s, 1 ≤ k := by
    intro k hk
    rcases mem_insert.1 hk with rfl | h
    exacts [ha, hs k h]
  rw [card_eq_sum_card_fiberwise (f := fun m => m a) (t := range (x / a + 1))]
  · refine sum_congr rfl fun r hr => ?_
    have hr' : a * r ≤ x := by
      have := Nat.lt_succ_iff.1 (mem_range.1 hr)
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha).1 this
    refine card_nbij' (fun m => m.erase a) (fun m => m + Finsupp.single a r) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨h1, h2⟩ := mem_filter.1 hm
      obtain ⟨h3, h4⟩ := (mem_cnt hs').1 h1
      refine (mem_cnt hs).2 ⟨?_, ?_⟩
      · rw [Finsupp.support_erase]
        intro k hk
        exact (mem_insert.1 (h3 (mem_of_mem_erase hk))).resolve_left (ne_of_mem_erase hk)
      · rw [sum_insert has, h2] at h4
        have : ∑ k ∈ s, k * (m.erase a) k = ∑ k ∈ s, k * m k :=
          sum_congr rfl fun k hk => by rw [Finsupp.erase_ne (ne_of_mem_of_not_mem hk has)]
        change ∑ k ∈ s, k * (m.erase a) k ≤ _
        omega
    · intro m hm
      obtain ⟨h3, h4⟩ := (mem_cnt hs).1 hm
      have h0 : m a = 0 := by
        by_contra h; exact has (h3 (Finsupp.mem_support_iff.2 h))
      refine mem_filter.2 ⟨(mem_cnt hs').2 ⟨?_, ?_⟩, ?_⟩
      · refine Finsupp.support_add.trans (union_subset (h3.trans (subset_insert _ _)) ?_)
        exact Finsupp.support_single_subset.trans (singleton_subset_iff.2 (mem_insert_self _ _))
      · have : ∑ k ∈ s, k * (m + Finsupp.single a r) k = ∑ k ∈ s, k * m k :=
          sum_congr rfl fun k hk => by
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hk has), add_zero]
        rw [sum_insert has, this]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, h0, zero_add]
        omega
      · simp [h0]
    · intro m hm
      have h2 : m a = r := (mem_filter.1 hm).2
      change m.erase a + Finsupp.single a r = m
      rw [← h2]; exact Finsupp.erase_add_single a m
    · intro m hm
      obtain ⟨h3, -⟩ := (mem_cnt hs).1 hm
      have h0 : a ∉ m.support := fun h => has (h3 h)
      change (m + Finsupp.single a r).erase a = m
      rw [Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.erase_of_notMem_support h0]
  · intro m hm
    obtain ⟨-, h4⟩ := (mem_cnt hs').1 hm
    rw [sum_insert has] at h4
    refine mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha).2 ?_)))
    have : a * m a ≤ x := by omega
    rwa [mul_comm]

theorem pow_step_le (d : ℕ) {y a : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) :
    y ^ (d + 1) + (d + 1) * a * y ^ d ≤ (y + a) ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := mul_le_mul_of_nonneg_left ih (add_nonneg hy ha)
    have h2 : 0 ≤ ((d : ℝ) + 1) * a * a * y ^ d := by positivity
    have e : (y + a) ^ (d + 1 + 1) = (y + a) * (y + a) ^ (d + 1) := by ring
    rw [e]; push_cast
    refine le_trans ?_ h
    have : (y + a) * (y ^ (d + 1) + (d + 1) * a * y ^ d) =
      y ^ (d + 1 + 1) + ((d : ℝ) + 1 + 1) * a * y ^ (d + 1) + ((d : ℝ) + 1) * a * a * y ^ d := by ring
    linarith

theorem le_pow_step (d : ℕ) {y a : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) :
    (y + a) ^ (d + 1) ≤ y ^ (d + 1) + (d + 1) * a * (y + a) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := mul_le_mul_of_nonneg_left ih (add_nonneg hy ha)
    have h1 : y ^ (d + 1) ≤ (y + a) ^ (d + 1) := pow_le_pow_left₀ hy (by linarith) _
    have h2 := mul_le_mul_of_nonneg_left h1 ha
    have e : (y + a) ^ (d + 1 + 1) = (y + a) * (y + a) ^ (d + 1) := by ring
    have e2 : (y + a) * (y ^ (d + 1) + (d + 1) * a * (y + a) ^ d) =
      y ^ (d + 1 + 1) + a * y ^ (d + 1) + ((d : ℝ) + 1) * a * (y + a) ^ (d + 1) := by ring
    rw [e2, ← e] at h
    push_cast; linarith

theorem card_cnt_le {s : Finset ℕ} (hs : ∀ k ∈ s, 1 ≤ k) (x : ℕ) :
    ((cnt s x).card : ℝ) * ((s.card.factorial : ℝ) * ∏ k ∈ s, (k : ℝ)) ≤
      ((x : ℝ) + ∑ k ∈ s, (k : ℝ)) ^ s.card := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have : (cnt ∅ x).card ≤ 1 := by
      refine (card_filter_le _ _).trans ?_
      simp
    simpa using this
  | insert a s has ih =>
    have ha : 1 ≤ a := hs a (mem_insert_self _ _)
    have hs2 : ∀ k ∈ s, 1 ≤ k := fun k hk => hs k (mem_insert_of_mem hk)
    have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    rw [card_cnt_insert hs2 ha has, card_insert_of_notMem has, prod_insert has, sum_insert has,
      Nat.factorial_succ]
    set d := s.card
    set σ : ℝ := ∑ k ∈ s, (k : ℝ) with hσ
    have hσ0 : 0 ≤ σ := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hx : ∀ r ∈ range (x / a + 1), (a : ℝ) * r ≤ x := by
      intro r hr
      have := (Nat.le_div_iff_mul_le ha).1 (Nat.lt_succ_iff.1 (mem_range.1 hr))
      rw [mul_comm] at this; exact_mod_cast this
    let g : ℕ → ℝ := fun r => ((x : ℝ) + σ + a - a * r) ^ (d + 1)
    have step : ∀ r ∈ range (x / a + 1),
        ((cnt s (x - a * r)).card : ℝ) * ((d.factorial : ℝ) * ∏ k ∈ s, (k : ℝ)) * ((d + 1) * a) ≤
          g r - g (r + 1) := by
      intro r hr
      have h1 := hx r hr
      have h2 := ih hs2 (x - a * r)
      rw [Nat.cast_sub (by exact_mod_cast h1)] at h2
      push_cast at h2
      have h3 := pow_step_le d (y := (x : ℝ) - a * r + σ) (a := a) (by linarith) haR
      have h4 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ (d + 1) * a by positivity)
      refine h4.trans ?_
      have e1 : g r = ((x : ℝ) - a * r + σ + a) ^ (d + 1) := by simp only [g]; ring
      have e2 : g (r + 1) = ((x : ℝ) - a * r + σ) ^ (d + 1) := by
        simp only [g]; push_cast; ring
      rw [e1, e2]; linarith
    have h5 := sum_le_sum step
    rw [sum_range_sub', ← sum_mul, ← sum_mul] at h5
    have h6 : 0 ≤ g (x / a + 1) := by
      have := hx (x / a) (by simp)
      refine pow_nonneg ?_ _
      push_cast; linarith
    have e0 : g 0 = ((x : ℝ) + (a + σ)) ^ (d + 1) := by simp only [g]; push_cast; ring
    push_cast
    rw [← e0]
    refine le_trans (le_of_eq ?_) (h5.trans (by linarith))
    ring

theorem le_card_cnt {s : Finset ℕ} (hs : ∀ k ∈ s, 1 ≤ k) (x : ℕ) :
    (x : ℝ) ^ s.card ≤ ((cnt s x).card : ℝ) * ((s.card.factorial : ℝ) * ∏ k ∈ s, (k : ℝ)) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have : 0 < (cnt ∅ x).card := card_pos.2 ⟨0, (mem_cnt (by simp)).2 (by simp)⟩
    have : (1 : ℝ) ≤ (cnt ∅ x).card := by exact_mod_cast this
    simpa using this
  | insert a s has ih =>
    have ha : 1 ≤ a := hs a (mem_insert_self _ _)
    have hs2 : ∀ k ∈ s, 1 ≤ k := fun k hk => hs k (mem_insert_of_mem hk)
    have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    rw [card_cnt_insert hs2 ha has, card_insert_of_notMem has, prod_insert has, Nat.factorial_succ]
    set d := s.card
    have hx : ∀ r ∈ range (x / a + 1), (a : ℝ) * r ≤ x := by
      intro r hr
      have := (Nat.le_div_iff_mul_le ha).1 (Nat.lt_succ_iff.1 (mem_range.1 hr))
      rw [mul_comm] at this; exact_mod_cast this
    let g : ℕ → ℝ := fun r => (max ((x : ℝ) - a * r) 0) ^ (d + 1)
    have step : ∀ r ∈ range (x / a + 1), g r - g (r + 1) ≤
        ((cnt s (x - a * r)).card : ℝ) * ((d.factorial : ℝ) * ∏ k ∈ s, (k : ℝ)) * ((d + 1) * a) := by
      intro r hr
      have h1 := hx r hr
      have h2 := ih hs2 (x - a * r)
      rw [Nat.cast_sub (by exact_mod_cast h1)] at h2
      push_cast at h2
      have h4 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ (d + 1) * a by positivity)
      refine le_trans ?_ h4
      have hz : (0 : ℝ) ≤ x - a * r := by linarith
      have e1 : g r = ((x : ℝ) - a * r) ^ (d + 1) := by simp only [g]; rw [max_eq_left hz]
      have e2 : g (r + 1) = (max ((x : ℝ) - a * r - a) 0) ^ (d + 1) := by
        simp only [g]; push_cast; ring_nf
      rw [e1, e2]
      rcases le_total 0 ((x : ℝ) - a * r - a) with h | h
      · rw [max_eq_left h]
        have := le_pow_step d h haR
        rw [sub_add_cancel] at this; linarith
      · rw [max_eq_right h, zero_pow (Nat.succ_ne_zero d), sub_zero, pow_succ]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hz _)
        have : (0 : ℝ) ≤ d * a := by positivity
        linarith
    have h5 := sum_le_sum step
    rw [sum_range_sub', ← sum_mul, ← sum_mul] at h5
    have h6 : g (x / a + 1) = 0 := by
      have h7 : x < a * (x / a + 1) := by
        have := Nat.lt_mul_div_succ x ha; exact this
      have h8 : (x : ℝ) < a * ((x / a : ℕ) + 1) := by exact_mod_cast h7
      simp only [g]; push_cast
      rw [max_eq_right (by linarith), zero_pow (Nat.succ_ne_zero d)]
    have e0 : g 0 = (x : ℝ) ^ (d + 1) := by simp [g]
    rw [h6, e0, sub_zero] at h5
    push_cast
    refine h5.trans (le_of_eq ?_)
    ring

end Forcibly
