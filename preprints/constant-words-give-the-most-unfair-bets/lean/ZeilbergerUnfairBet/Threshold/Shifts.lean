import ZeilbergerUnfairBet.Threshold.Approx

/-!
# The numbers of a pair of long words
-/

open Finset

namespace LittThreshold

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem inv_bounds (hq : 2 ≤ q) : 0 < (q:ℝ)⁻¹ ∧ (q:ℝ)⁻¹ ≤ 1 / 2 := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  exact ⟨by positivity, by rw [one_div]; exact inv_anti₀ (by norm_num) h2⟩

omit [NeZero q] in
theorem pow_tail (hq : 2 ≤ q) (l m : ℕ) : ∑ s ∈ range l, (if m < s then ((q:ℝ)⁻¹) ^ s else 0) ≤ (1 / 2) ^ m := by
  obtain ⟨h0, h1⟩ := inv_bounds hq
  have key : ∀ k, ∑ s ∈ range (m + 1 + k), (if m < s then ((q:ℝ)⁻¹) ^ s else 0) ≤ (1 / 2) ^ m - (1 / 2) ^ (m + k) := by
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_eq_zero]
      · simp
      · intro s hs; rw [if_neg]; have := mem_range.1 hs; omega
    | succ k ih =>
      rw [← add_assoc, sum_range_succ, if_pos (by omega)]
      have : ((q:ℝ)⁻¹) ^ (m + 1 + k) ≤ (1 / 2) ^ (m + 1 + k) := pow_le_pow_left₀ h0.le h1 _
      have e : ((1:ℝ) / 2) ^ (m + k) = 2 * (1 / 2) ^ (m + 1 + k) := by rw [show m + 1 + k = m + k + 1 by ring, pow_succ]; ring
      have e2 : ((1:ℝ) / 2) ^ (m + (k + 1)) = (1 / 2) ^ (m + 1 + k) := by congr 1; ring
      rw [e2]; linarith
  have h2 : 0 ≤ ((1:ℝ) / 2) ^ (m + l) := by positivity
  refine le_trans ?_ ((key l).trans (by linarith))
  refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s _ _ => ?_
  split_ifs <;> positivity

open Classical in
/-- The overlaps up to `m`. -/
noncomputable def Sh (l m : ℕ) (u v : ℕ → Fin q) : Finset ℕ := (range (m + 1)).filter fun s => 0 < s ∧ Shift l u v s

omit [NeZero q] in
theorem mem_Sh {l m s : ℕ} {u v : ℕ → Fin q} : s ∈ Sh l m u v ↔ s ≤ m ∧ 0 < s ∧ Shift l u v s := by
  classical simp [Sh]

omit [NeZero q] in
theorem vv_le_Sh (hq : 2 ≤ q) {l m : ℕ} (u v : ℕ → Fin q) :
    vv l u v ≤ ∑ s ∈ Sh l m u v, ((q:ℝ)⁻¹) ^ s + (1 / 2) ^ m := by
  classical
  have h0 := (inv_bounds hq).1
  have h : vv l u v ≤ ∑ s ∈ range l, (if s ∈ Sh l m u v then ((q:ℝ)⁻¹) ^ s else 0) +
      ∑ s ∈ range l, (if m < s then ((q:ℝ)⁻¹) ^ s else 0) := by
    rw [vv, ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have hp : 0 ≤ ((q:ℝ)⁻¹) ^ s := by positivity
    by_cases h1 : 0 < s ∧ Shift l u v s
    · rw [if_pos h1]
      by_cases h2 : m < s
      · rw [if_pos h2]; split_ifs <;> linarith
      · rw [if_pos (mem_Sh.2 ⟨by omega, h1⟩), if_neg h2, add_zero]
    · rw [if_neg h1]; split_ifs <;> positivity
  refine h.trans (add_le_add ?_ (pow_tail hq l m))
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun s hs => (mem_filter.1 hs).2) fun s _ _ => by positivity

omit [NeZero q] in
theorem one_add_vv {l : ℕ} (hl : 0 < l) (B : ℕ → Fin q) [DecidablePred fun s => Shift l B B s] :
    1 + vv l B B = ∑ s ∈ (range l).filter (fun s => Shift l B B s), ((q:ℝ)⁻¹) ^ s := by
  classical
  rw [sum_filter, vv]
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [sum_range_succ', sum_range_succ']
  have : Shift (k + 1) B B 0 := fun i _ => rfl
  simp [this, add_comm]

omit [NeZero q] in
/-- Overlaps that differ from the first one in periods of `B`. -/
theorem sum_le_shift (hq : 2 ≤ q) {l s0 : ℕ} (hl : 0 < l) (B : ℕ → Fin q) (S : Finset ℕ)
    (h : ∀ s ∈ S, s0 ≤ s ∧ s < l ∧ Shift l B B (s - s0)) :
    ∑ s ∈ S, ((q:ℝ)⁻¹) ^ s ≤ ((q:ℝ)⁻¹) ^ s0 * (1 + vv l B B) := by
  classical
  have h0 := (inv_bounds hq).1
  have hi : Set.InjOn (fun s => s - s0) (S : Set ℕ) := by
    intro a ha b hb hab
    have := (h a ha).1; have := (h b hb).1; simp only at hab; omega
  rw [one_add_vv hl, mul_sum]
  calc ∑ s ∈ S, ((q:ℝ)⁻¹) ^ s = ∑ s ∈ S.image (fun s => s - s0), ((q:ℝ)⁻¹) ^ s0 * ((q:ℝ)⁻¹) ^ s := by
        rw [sum_image hi]
        refine sum_congr rfl fun s hs => ?_
        rw [← pow_add, Nat.add_sub_cancel' (h s hs).1]
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun s _ _ => by positivity
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hj
        obtain ⟨a, b, c⟩ := h s hs
        exact mem_filter.2 ⟨mem_range.2 (by omega), c⟩

omit [NeZero q] in
theorem period_mod {l b : ℕ} {B : ℕ → Fin q} (hb : 0 < b) (h : Shift l B B b) : ∀ i, i < l → B i = B (i % b) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases h1 : i < b
    · rw [Nat.mod_eq_of_lt h1]
    · have h2 := h (i - b) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h2
      have h3 : (i - b) % b = i % b := (Nat.mod_eq_sub_mod (by omega)).symm
      exact h2.trans ((ih (i - b) (by omega) (by omega)).trans (by rw [h3]))

omit [NeZero q] in
/-- A period of a long part of `B` is a multiple of the smallest period of `B`. -/
theorem seg_period {l a b d : ℕ} {B : ℕ → Fin q} (hb : MinPeriod l B b)
    (h : ∀ i, a ≤ i → i < a + b → B (i + d) = B i) (hl : a + b + d ≤ l) : b ∣ d := by
  have hb0 := hb.1
  have hm := period_mod hb0 hb.2.1
  have h1 : Shift l B B (d % b) := by
    intro i hi
    obtain ⟨j, hj1, hj2, hj3⟩ : ∃ j, a ≤ j ∧ j < a + b ∧ j % b = i % b := by
      refine ⟨a + (i + (b - a % b)) % b, by omega, by have := Nat.mod_lt (i + (b - a % b)) hb0; omega, ?_⟩
      have h3 := Nat.mod_lt a hb0
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h4 := Nat.div_add_mod a b
      have h5 : a + (i + (b - a % b)) = i + b * (a / b + 1) := by rw [Nat.mul_add, mul_one]; omega
      rw [h5, Nat.add_mul_mod_self_left]
    have e1 : (i + d % b) % b = (j + d) % b := by
      rw [Nat.add_mod_mod, Nat.add_mod i d, Nat.add_mod j d, hj3]
    rw [hm _ hi, e1, ← hm _ (by omega), h j hj1 hj2, hm j (by omega), hj3, ← hm i (by omega)]
  by_contra h2
  have h3 : 0 < d % b := Nat.pos_of_ne_zero fun h0 => h2 (Nat.dvd_of_mod_eq_zero h0)
  exact absurd (hb.2.2 _ h3 h1) (by have := Nat.mod_lt d hb0; omega)

/-- The sum over the short overlaps of `B` with another word, on one side or on the other. -/
theorem cross_le (hq : 2 ≤ q) {l m b : ℕ} (hm : 6 * m ≤ l) (hm0 : 0 < m) {A B : ℕ → Fin q} (hb : MinPeriod l B b) (hbm : b ≤ m) :
    ∑ s ∈ Sh l m A B, ((q:ℝ)⁻¹) ^ s ≤ (q:ℝ)⁻¹ * (1 + vv l B B) ∧
    ∑ s ∈ Sh l m B A, ((q:ℝ)⁻¹) ^ s ≤ (q:ℝ)⁻¹ * (1 + vv l B B) := by
  classical
  obtain ⟨h0, h1⟩ := inv_bounds hq
  have hV := vv_nonneg l B B
  have main : ∀ S : Finset ℕ, (∀ s ∈ S, 0 < s ∧ s ≤ m) → (∀ s ∈ S, ∀ s' ∈ S, s ≤ s' → b ∣ s' - s) →
      ∑ s ∈ S, ((q:ℝ)⁻¹) ^ s ≤ (q:ℝ)⁻¹ * (1 + vv l B B) := by
    intro S hS hd
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp only [sum_empty]; positivity
    · have hmem := S.min'_mem hne
      have h2 := sum_le_shift hq (l := l) (s0 := S.min' hne) (by omega) B S fun s hs => by
        have h3 := S.min'_le s hs
        obtain ⟨k, hk⟩ := hd _ hmem s hs h3
        exact ⟨h3, by have := (hS s hs).2; omega, by rw [hk]; exact shift_mul hb.2.1 k⟩
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      calc _ ≤ ((q:ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one h0.le (by linarith) (hS _ hmem).1
        _ = _ := pow_one _
  constructor
  · refine main _ (fun s hs => ⟨(mem_Sh.1 hs).2.1, (mem_Sh.1 hs).1⟩) fun s hs s' hs' hss => ?_
    obtain ⟨a1, a2, a3⟩ := mem_Sh.1 hs
    obtain ⟨b1, b2, b3⟩ := mem_Sh.1 hs'
    exact (one_overlap a3 hb).2 s' hss b3 (by omega) (by omega)
  · refine main _ (fun s hs => ⟨(mem_Sh.1 hs).2.1, (mem_Sh.1 hs).1⟩) fun s hs s' hs' hss => ?_
    obtain ⟨a1, a2, a3⟩ := mem_Sh.1 hs
    obtain ⟨b1, b2, b3⟩ := mem_Sh.1 hs'
    refine seg_period (a := s) hb (fun i hi1 hi2 => ?_) (by omega)
    have e1 := a3 (i - s) (by omega)
    have e2 := b3 (i - s) (by omega)
    rw [Nat.sub_add_cancel hi1] at e1
    rw [show i - s + s' = i + (s' - s) by omega] at e2
    rw [e1, e2]

omit [NeZero q] in
theorem exists_minPeriod {l s : ℕ} {B : ℕ → Fin q} (hs : 0 < s) (h : Shift l B B s) : ∃ b ≤ s, MinPeriod l B b := by
  classical
  have hex : ∃ b, 0 < b ∧ Shift l B B b := ⟨s, hs, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex ⟨hs, h⟩, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun t ht1 ht2 => Nat.find_min' hex ⟨ht1, ht2⟩⟩

/-- The numbers of a pair when `B` is not constant. -/
theorem nonconst_pair (hq : 2 ≤ q) {l m : ℕ} (hm : 6 * m ≤ l) (hm0 : 0 < m) {A B : ℕ → Fin q} (hB : ¬ Shift l B B 1) :
    gW l A B ≤ (1 / 2) ^ m ∨
      (vv l B B ≤ ((q:ℝ)⁻¹) ^ 2 * (1 + vv l B B) + (1 / 2) ^ m ∧
        (1 - (q:ℝ)⁻¹) * (1 + vv l B B) + vv l A A - 2 * (1 / 2) ^ m ≤ eW l A B) := by
  classical
  obtain ⟨h0, h1⟩ := inv_bounds hq
  have hU := vv_nonneg l A A
  have hV := vv_nonneg l B B
  have ht : (0:ℝ) < (1 / 2) ^ m := by positivity
  have hBB := vv_le_Sh hq (l := l) (m := m) B B
  by_cases hs : (Sh l m B B).Nonempty
  swap
  · left
    rw [not_nonempty_iff_eq_empty.1 hs, sum_empty] at hBB
    unfold gW; linarith
  obtain ⟨s, hs⟩ := hs
  obtain ⟨s1, s2, s3⟩ := mem_Sh.1 hs
  obtain ⟨b, hbs, hb⟩ := exists_minPeriod s2 s3
  have hb2 : 2 ≤ b := by
    rcases Nat.lt_or_ge b 2 with h | h
    · have := hb.1; have : b = 1 := by omega
      subst this; exact absurd hb.2.1 hB
    · exact h
  by_cases hboth : (Sh l m A B).Nonempty ∧ (Sh l m B A).Nonempty
  · left
    obtain ⟨⟨s', hs'⟩, t, ht'⟩ := hboth
    obtain ⟨a1, a2, a3⟩ := mem_Sh.1 hs'
    obtain ⟨b1, b2, b3⟩ := mem_Sh.1 ht'
    obtain ⟨p, hp1, hp⟩ := exists_minPeriod (by omega : 0 < s' + t) (shift_trans a3 b3)
    have c1 := (both_overlap a3 b3 hp (by omega) (by omega)).2.1
    have c2 := (both_overlap b3 a3 hb (by omega) (by omega)).2.1
    have hpb : p = b := le_antisymm (hp.2.2 _ hb.1 c2) (hb.2.2 _ hp.1 c1)
    have hsub : ∑ s ∈ Sh l m B B, ((q:ℝ)⁻¹) ^ s ≤ vv l A A := by
      rw [vv, ← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => by positivity
      obtain ⟨d1, d2, d3⟩ := mem_Sh.1 hs
      refine mem_filter.2 ⟨mem_range.2 (by omega), d2, ?_⟩
      exact (short_periods hp (by omega)).2 (hpb ▸ (short_periods hb (by omega)).1 d3)
    unfold gW; linarith
  · right
    obtain ⟨hAB, hBA⟩ := cross_le hq hm hm0 (A := A) hb (hbs.trans s1)
    have hA := vv_le_Sh hq (l := l) (m := m) A B
    have hA' := vv_le_Sh hq (l := l) (m := m) B A
    constructor
    · refine hBB.trans (add_le_add_left ?_ _)
      refine (sum_le_shift hq (s0 := b) (by omega) B _ fun s hs => ?_).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0.le (by linarith) hb2) (by linarith))
      obtain ⟨d1, d2, d3⟩ := mem_Sh.1 hs
      obtain ⟨k, hk⟩ := (short_periods hb (by omega)).1 d3
      refine ⟨hb.2.2 _ d2 d3, by omega, ?_⟩
      have : s - b = b * (k - 1) := by rw [hk, Nat.mul_sub, mul_one]
      rw [this]; exact shift_mul hb.2.1 _
    · unfold eW
      rcases not_and_or.1 hboth with h | h <;> rw [not_nonempty_iff_eq_empty] at h
      · rw [h, sum_empty] at hA; linarith
      · rw [h, sum_empty] at hA'; linarith

end LittThreshold
