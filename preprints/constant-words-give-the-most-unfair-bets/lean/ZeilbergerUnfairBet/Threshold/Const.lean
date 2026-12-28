import ZeilbergerUnfairBet.Threshold.Shifts

/-!
# The numbers of a pair with a constant word
-/

open Finset

namespace LittThreshold

set_option linter.unusedSectionVars false

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q} {c : Fin q}

theorem vv_mono_set (hq : 2 ≤ q) {u v u' v' : ℕ → Fin q} (h : ∀ s, 0 < s → s < l → Shift l u v s → Shift l u' v' s) :
    vv l u v ≤ vv l u' v' := by
  classical
  have h0 := (inv_bounds hq).1
  refine sum_le_sum fun s hs => ?_
  by_cases h1 : 0 < s ∧ Shift l u v s
  · rw [if_pos h1, if_pos ⟨h1.1, h s h1.1 (mem_range.1 hs) h1.2⟩]
  · rw [if_neg h1]; split_ifs <;> positivity

theorem vv_zero {u v : ℕ → Fin q} (h : ∀ s, 0 < s → s < l → ¬ Shift l u v s) : vv l u v = 0 := by
  classical
  refine sum_eq_zero fun s hs => if_neg fun h1 => h s h1.1 (mem_range.1 hs) h1.2

theorem vv_full {u v : ℕ → Fin q} (h : ∀ s, 0 < s → s < l → Shift l u v s) : vv l u v = Gl q l := by
  classical
  refine sum_congr rfl fun s hs => ?_
  by_cases h1 : 0 < s
  · rw [if_pos ⟨h1, h s h1 (mem_range.1 hs)⟩, if_pos h1]
  · rw [if_neg (fun h => h1 h.1), if_neg h1]

/-- Without the overlap `1`. -/
theorem vv_le_sub (hq : 2 ≤ q) (hl : 2 ≤ l) {u v : ℕ → Fin q} (h : ¬ Shift l u v 1) : vv l u v ≤ Gl q l - (q:ℝ)⁻¹ := by
  classical
  have h0 := (inv_bounds hq).1
  have h2 : vv l u v + ∑ s ∈ range l, (if s = 1 then ((q:ℝ)⁻¹) ^ s else 0) ≤ Gl q l := by
    rw [vv, Gl, ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    by_cases h1 : s = 1
    · subst h1; rw [if_neg (fun h' => h h'.2)]; simp
    · rw [if_neg h1, add_zero]
      by_cases h3 : 0 < s
      · rw [if_pos h3]; split_ifs
        · exact le_rfl
        · positivity
      · simp [h3]
  rw [sum_ite_eq' (range l) 1, if_pos (mem_range.2 (by omega)), pow_one] at h2
  linarith

theorem vv_eq_sub (hl : 2 ≤ l) {u v : ℕ → Fin q} (h : ¬ Shift l u v 1) (h' : ∀ s, 2 ≤ s → s < l → Shift l u v s) :
    vv l u v = Gl q l - (q:ℝ)⁻¹ := by
  classical
  have h2 : vv l u v + ∑ s ∈ range l, (if s = 1 then ((q:ℝ)⁻¹) ^ s else 0) = Gl q l := by
    rw [vv, Gl, ← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    by_cases h1 : s = 1
    · subst h1; rw [if_neg (fun h' => h h'.2)]; simp
    · rw [if_neg h1, add_zero]
      by_cases h3 : 0 < s
      · rw [if_pos h3, if_pos ⟨h3, h' s (by omega) (mem_range.1 hs)⟩]
      · simp [h3]
  rw [sum_ite_eq' (range l) 1, if_pos (mem_range.2 (by omega)), pow_one] at h2
  linarith

theorem vv_le_tail (hq : 2 ≤ q) {m : ℕ} {u v : ℕ → Fin q} (h : ∀ s, 0 < s → s < l → Shift l u v s → m < s) :
    vv l u v ≤ (1 / 2) ^ m := by
  classical
  have h0 := (inv_bounds hq).1
  refine (sum_le_sum fun s hs => ?_).trans (pow_tail hq l m)
  by_cases h1 : 0 < s ∧ Shift l u v s
  · rw [if_pos h1, if_pos (h s h1.1 (mem_range.1 hs) h1.2)]
  · rw [if_neg h1]; split_ifs <;> positivity

theorem shift_BA (hB : ∀ i < l, B i = c) (s : ℕ) : Shift l B A s ↔ ∀ i, i + s < l → A i = c :=
  forall₂_congr fun i hi => by rw [hB _ hi]; exact eq_comm

theorem shift_AB (hB : ∀ i < l, B i = c) (s : ℕ) : Shift l A B s ↔ ∀ i, i + s < l → A (i + s) = c :=
  forall₂_congr fun i hi => by rw [hB i (by omega)]

theorem vv_const (hB : ∀ i < l, B i = c) : vv l B B = Gl q l :=
  vv_full fun s _ _ => (shift_BA hB s).2 fun i hi => hB i (by omega)

/-- The bounds without error. -/
theorem const_exact (hq : 2 ≤ q) (hB : ∀ i < l, B i = c) :
    vv l B A * vv l A B ≤ vv l A A * Gl q l ∧ vv l B A + vv l A B ≤ vv l A A + Gl q l := by
  have hP := vv_nonneg l B A
  have hQ := vv_nonneg l A B
  have hU := vv_nonneg l A A
  have hP' := vv_le l B A
  have hQ' := vv_le l A B
  have both : ∀ s, Shift l B A s → Shift l A B s → Shift l A A s := fun s h1 h2 i hi => by
    rw [(shift_AB hB s).1 h2 i hi, (shift_BA hB s).1 h1 i hi]
  by_cases h : ∀ s, Shift l B A s → Shift l A B s
  · have := vv_mono_set hq (l := l) (u := B) (v := A) (u' := A) (v' := A) fun s _ _ h1 => both s h1 (h s h1)
    exact ⟨mul_le_mul this hQ' hQ hU, by linarith⟩
  · push Not at h
    obtain ⟨s0, h1, h2⟩ := h
    have : vv l A B ≤ vv l A A := vv_mono_set hq fun s _ _ h3 => by
      refine both s ?_ h3
      rw [shift_BA hB] at h1 ⊢
      rcases le_total s0 s with h4 | h4
      · exact fun i hi => h1 i (by omega)
      · exfalso; apply h2
        rw [shift_AB hB] at h3 ⊢
        intro i hi
        have := h3 (i + s0 - s) (by omega)
        rwa [show i + s0 - s + s = i + s0 by omega] at this
    exact ⟨by rw [mul_comm]; exact mul_le_mul this hP' hP hU, by linarith⟩

/-- The rivals with a constant word. -/
theorem const_rival (hq : 2 ≤ q) {m : ℕ} (hl : 2 ≤ l) (hm : 2 * m ≤ l) (hB : ∀ i < l, B i = c)
    (h1 : ¬ Shift l B A 1) (h2 : ¬ Shift l A B 1) (h3 : ¬ Shift l A A 1) :
    (vv l A A ≤ (1 / 2) ^ m ∧ 1 + (q:ℝ)⁻¹ - (1 / 2) ^ m ≤ eW l A B) ∨
    (vv l A A ≤ Gl q l - (q:ℝ)⁻¹ ∧ 1 + Gl q l + vv l A A - 2 * (1 / 2) ^ m ≤ eW l A B) := by
  classical
  have hU := vv_nonneg l A A
  have hP := vv_le_sub hq hl h1
  have hQ := vv_le_sub hq hl h2
  have hV := vv_const hB
  by_cases hp : ∃ s, 0 < s ∧ s ≤ m ∧ Shift l B A s
  · left
    have hex : ∃ s, 0 < s ∧ Shift l B A s := by obtain ⟨s, a, _, b⟩ := hp; exact ⟨s, a, b⟩
    obtain ⟨s, a1, a2, a3⟩ := hp
    set s0 := Nat.find hex with hs0
    have b1 : s0 ≤ s := Nat.find_min' hex ⟨a1, a3⟩
    obtain ⟨b2, b3⟩ := Nat.find_spec hex
    rw [← hs0] at b2 b3
    have b4 : s0 ≠ 1 := fun h => h1 (h ▸ b3)
    rw [shift_BA hB] at b3
    have b5 : A (l - s0) ≠ c := by
      intro h
      refine Nat.find_min hex (m := s0 - 1) (by omega) ⟨by omega, (shift_BA hB _).2 fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (l - s0) with h' | h'
      · exact b3 i (by omega)
      · rwa [show i = l - s0 by omega]
    have hU' : vv l A A ≤ (1 / 2) ^ m := vv_le_tail hq fun t t1 t2 t3 => by
      by_contra h
      have := t3 (l - s0 - t) (by omega)
      rw [show l - s0 - t + t = l - s0 by omega, b3 (l - s0 - t) (by omega)] at this
      exact b5 this
    have hQ' : vv l A B ≤ (1 / 2) ^ m := vv_le_tail hq fun t t1 t2 t3 => by
      by_contra h
      have := (shift_AB hB t).1 t3 (l - s0 - t) (by omega)
      rw [show l - s0 - t + t = l - s0 by omega] at this
      exact b5 this
    exact ⟨hU', by unfold eW; rw [hV]; linarith⟩
  by_cases hr : ∃ s, 0 < s ∧ s ≤ m ∧ Shift l A B s
  · left
    have hex : ∃ s, 0 < s ∧ Shift l A B s := by obtain ⟨s, a, _, b⟩ := hr; exact ⟨s, a, b⟩
    obtain ⟨s, a1, a2, a3⟩ := hr
    set s0 := Nat.find hex with hs0
    have b1 : s0 ≤ s := Nat.find_min' hex ⟨a1, a3⟩
    obtain ⟨b2, b3⟩ := Nat.find_spec hex
    rw [← hs0] at b2 b3
    have b4 : s0 ≠ 1 := fun h => h2 (h ▸ b3)
    rw [shift_AB hB] at b3
    have b5 : A (s0 - 1) ≠ c := by
      intro h
      refine Nat.find_min hex (m := s0 - 1) (by omega) ⟨by omega, (shift_AB hB _).2 fun i hi => ?_⟩
      rcases Nat.eq_zero_or_pos i with h' | h'
      · subst h'; rwa [zero_add]
      · have := b3 (i - 1) (by omega)
        rwa [show i - 1 + s0 = i + (s0 - 1) by omega] at this
    have hU' : vv l A A ≤ (1 / 2) ^ m := vv_le_tail hq fun t t1 t2 t3 => by
      by_contra h
      have h4 := t3 (s0 - 1) (by omega)
      have h5 := b3 (t - 1) (by omega)
      rw [show t - 1 + s0 = s0 - 1 + t by omega, h4] at h5
      exact b5 h5
    have hP' : vv l B A ≤ (1 / 2) ^ m := vv_le_tail hq fun t t1 t2 t3 => by
      by_contra h
      exact b5 ((shift_BA hB t).1 t3 (s0 - 1) (by omega))
    exact ⟨hU', by unfold eW; rw [hV]; linarith⟩
  · right
    push Not at hp hr
    have hP' : vv l B A ≤ (1 / 2) ^ m := vv_le_tail hq fun t t1 _ t3 => by
      by_contra h; exact hp t t1 (by omega) t3
    have hQ' : vv l A B ≤ (1 / 2) ^ m := vv_le_tail hq fun t t1 _ t3 => by
      by_contra h; exact hr t t1 (by omega) t3
    exact ⟨vv_le_sub hq hl h3, by unfold eW; rw [hV]; linarith⟩

/-- The conjectured bets. -/
theorem conj_values (hl : 2 ≤ l) (hB : ∀ i < l, B i = c) (hAB : ∃ i < l, A i ≠ B i) (h : Shift l B A 1 ∨ Shift l A B 1) :
    gW l A B = Gl q l ∧ tW l A B = (1 + Gl q l) ^ 2 ∧ eW l A B = 1 := by
  have hV := vv_const hB
  obtain ⟨i, hi, hne⟩ := hAB
  rw [hB i hi] at hne
  rcases h with h | h
  · rw [shift_BA hB] at h
    have h1 : i = l - 1 := by by_contra h'; exact hne (h i (by omega))
    have hU : vv l A A = 0 := vv_zero fun s h2 h3 h4 => by
      have := h4 (l - 1 - s) (by omega)
      rw [show l - 1 - s + s = i by omega, h (l - 1 - s) (by omega)] at this
      exact hne this
    have hQ : vv l A B = 0 := vv_zero fun s h2 h3 h4 => by
      have := (shift_AB hB s).1 h4 (l - 1 - s) (by omega)
      rw [show l - 1 - s + s = i by omega] at this
      exact hne this
    have hP : vv l B A = Gl q l := vv_full fun s h2 h3 => (shift_BA hB s).2 fun j hj => h j (by omega)
    simp only [gW, tW, eW, hU, hQ, hP, hV]
    refine ⟨by ring, by ring, by ring⟩
  · rw [shift_AB hB] at h
    have h1 : i = 0 := by
      by_contra h'
      have := h (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      exact hne this
    subst h1
    have hU : vv l A A = 0 := vv_zero fun s h2 h3 h4 => by
      have h5 := h4 0 (by omega)
      have h6 := h (s - 1) (by omega)
      rw [show s - 1 + 1 = 0 + s by omega, h5] at h6
      exact hne h6
    have hP : vv l B A = 0 := vv_zero fun s h2 h3 h4 => hne ((shift_BA hB s).1 h4 0 (by omega))
    have hQ : vv l A B = Gl q l := vv_full fun s h2 h3 => (shift_AB hB s).2 fun j hj => by
      have := h (j + s - 1) (by omega)
      rwa [show j + s - 1 + 1 = j + s by omega] at this
    simp only [gW, tW, eW, hU, hQ, hP, hV]
    refine ⟨by ring, by ring, by ring⟩

/-- The rival `d d c … c`. -/
theorem rival_values (hl : 3 ≤ l) {d : Fin q} (hd : d ≠ c) (hB : ∀ i < l, B i = c) (h0 : A 0 = d) (h1 : A 1 = d)
    (hA : ∀ i, 2 ≤ i → A i = c) :
    gW l A B = Gl q l ∧ tW l A B = (1 + Gl q l) ^ 2 ∧ eW l A B = 1 + (q:ℝ)⁻¹ := by
  have hV := vv_const hB
  have hU : vv l A A = 0 := vv_zero fun s h2 h3 h4 => by
    rcases Nat.lt_or_ge 1 s with h | h
    · have := h4 0 (by omega)
      rw [zero_add, hA s h, h0] at this; exact hd this.symm
    · obtain rfl : s = 1 := by omega
      have := h4 1 (by omega)
      rw [hA 2 le_rfl, h1] at this; exact hd this.symm
  have hP : vv l B A = 0 := vv_zero fun s h2 h3 h4 => by
    have := (shift_BA hB s).1 h4 0 (by omega)
    rw [h0] at this; exact hd this
  have hQ : vv l A B = Gl q l - (q:ℝ)⁻¹ := vv_eq_sub (by omega)
    (fun h => by have := (shift_AB hB 1).1 h 0 (by omega); rw [zero_add, h1] at this; exact hd this)
    fun s h2 h3 => (shift_AB hB s).2 fun j hj => hA _ (by omega)
  simp only [gW, tW, eW, hU, hQ, hP, hV]
  refine ⟨by ring, by ring, by ring⟩

end LittThreshold
