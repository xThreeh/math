import ZeilbergerUnfairBet.Exact.Phases

/-!
# The overlaps of a word with a constant word
-/

open Finset Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ} [NeZero q] {l : ℕ} {A B : ℕ → Fin q} {c : Fin q}

/-- The word read from the end. -/
def rv (l : ℕ) (u : ℕ → Fin q) : ℕ → Fin q := fun k => u (l - 1 - k)

omit [NeZero q] in
theorem shift_rv (u v : ℕ → Fin q) (s : ℕ) : Shift l (rv l u) (rv l v) s ↔ Shift l v u s := by
  constructor
  · intro h i hi
    have := h (l - 1 - (i + s)) (by omega)
    simp only [rv] at this
    rw [show l - 1 - (l - 1 - (i + s) + s) = i by omega, show l - 1 - (l - 1 - (i + s)) = i + s by omega] at this
    exact this.symm
  · intro h i hi
    have := h (l - 1 - (i + s)) (by omega)
    simp only [rv]
    rw [show l - 1 - (i + s) + s = l - 1 - i by omega] at this
    exact this.symm

theorem vv_congr {u v u' v' : ℕ → Fin q} (h : ∀ s, 0 < s → s < l → (Shift l u v s ↔ Shift l u' v' s)) : vv l u v = vv l u' v' := by
  classical
  refine sum_congr rfl fun s hs => ?_
  have := mem_range.1 hs
  by_cases h0 : 0 < s
  · simp [h0, h s h0 this]
  · simp [h0]

theorem vv_rv (u v : ℕ → Fin q) : vv l (rv l u) (rv l v) = vv l v u := vv_congr fun s _ _ => shift_rv u v s

/-- The first letter different from `c` is the one with `i` letters after it. -/
def Cls (l i : ℕ) (A : ℕ → Fin q) (c : Fin q) : Prop := i < l ∧ (∀ k, k + i + 1 < l → A k = c) ∧ A (l - i - 1) ≠ c

omit [NeZero q] in
theorem Cls.exists {s : ℕ} (hs : s < l) (hAB : ∃ i < l, A i ≠ c) (h : ∀ k, k + s < l → A k = c) : ∃ i < s, Cls l i A c := by
  classical
  have h1 := Nat.find_spec hAB
  set k := Nat.find hAB
  have h2 : l ≤ k + s := by by_contra hc; exact h1.2 (h k (by omega))
  refine ⟨l - k - 1, by omega, by omega, fun j hj => ?_, ?_⟩
  · by_contra hc; exact Nat.find_min hAB (show j < k by omega) ⟨by omega, hc⟩
  · rw [show l - (l - k - 1) - 1 = k by omega]; exact h1.2

variable {i : ℕ}

theorem Cls.BA (h : Cls l i A c) (hB : ∀ i < l, B i = c) {s : ℕ} (hs : s < l) : Shift l B A s ↔ i < s := by
  rw [shift_BA hB]
  constructor
  · intro h1; by_contra hc; exact h.2.2 (h1 _ (by omega))
  · intro h1 k hk; exact h.2.1 k (by omega)

theorem Cls.AB (h : Cls l i A c) (hB : ∀ i < l, B i = c) {s : ℕ} (hs : s < l) (h1 : Shift l A B s) : l - i ≤ s := by
  rw [shift_AB hB] at h1
  by_contra hc
  have := h1 (l - i - 1 - s) (by have := h.1; omega)
  rw [show l - i - 1 - s + s = l - i - 1 by omega] at this
  exact h.2.2 this

omit [NeZero q] in
theorem Cls.AA (h : Cls l i A c) {s : ℕ} (hs0 : 0 < s) (hs : s < l) (h1 : Shift l A A s) : l - i ≤ s := by
  by_contra hc
  have := h1 (l - i - 1 - s) (by have := h.1; omega)
  rw [show l - i - 1 - s + s = l - i - 1 by omega, h.2.1 (l - i - 1 - s) (by have := h.1; omega)] at this
  exact h.2.2 this

theorem Cls.AA_AB (h : Cls l i A c) (hB : ∀ i < l, B i = c) (hl : 2 * i < l) {s : ℕ} (hs0 : 0 < s) (hs : s < l) :
    Shift l A A s ↔ Shift l A B s := by
  constructor
  · intro h1
    have h2 := h.AA hs0 hs h1
    intro k hk
    rw [h1 k hk, hB k (by omega), h.2.1 k (by omega)]
  · intro h1
    have h2 := h.AB hB hs h1
    intro k hk
    rw [h1 k hk, hB k (by omega), h.2.1 k (by omega)]

theorem Cls.values (hq : 2 ≤ q) (h : Cls l i A c) (hB : ∀ i < l, B i = c) (hl : 2 * i < l) :
    vv l B B = Gl q l ∧ vv l B A = Gl q l - (En q i - 1) ∧ vv l A B = vv l A A ∧ vv l A A ≤ (1 / 2) ^ (l - i - 1) := by
  classical
  refine ⟨vv_const hB, ?_, (vv_congr fun s h0 h1 => h.AA_AB hB hl h0 h1).symm, vv_le_tail hq fun s h0 h1 h2 => ?_⟩
  · have e1 : En q i - 1 = ∑ s ∈ range l, if 0 < s ∧ s ≤ i then ((q:ℝ)⁻¹) ^ s else 0 := by
      rw [En, sum_range_succ', pow_zero, add_sub_cancel_right]
      have : ∑ s ∈ range l, (if 0 < s ∧ s ≤ i then ((q:ℝ)⁻¹) ^ s else 0) = ∑ s ∈ range (i + 1), (if 0 < s ∧ s ≤ i then ((q:ℝ)⁻¹) ^ s else 0) := by
        refine (sum_subset (range_mono (by have := h.1; omega)) fun s _ hs => ?_).symm
        rw [mem_range] at hs; rw [if_neg (by omega)]
      rw [this, sum_range_succ']
      simp only [lt_irrefl, false_and, if_false, add_zero]
      refine sum_congr rfl fun s hs => ?_
      have := mem_range.1 hs
      rw [if_pos (by omega)]
    rw [e1, Gl, vv, ← sum_sub_distrib]
    refine sum_congr rfl fun s hs => ?_
    have := h.BA hB (mem_range.1 hs)
    by_cases h0 : 0 < s
    · by_cases h1 : i < s
      · simp [h0, this.2 h1, not_le.2 h1]
      · simp [h0, this, h1, not_lt.1 h1]
    · simp [h0]
  · have := h.AA h0 h1 h2; have := h.1; omega

/-! ### Periodic words -/

omit [NeZero q] in
/-- A word with a short period is constant if it begins or ends with enough letters `c`. -/
theorem period_const {p s : ℕ} (hp : 0 < p) (h : Shift l A A p) (hs : s + p ≤ l) (h1 : (∀ k, k + s < l → A k = c) ∨ ∀ k, k + s < l → A (k + s) = c) :
    ∀ k < l, A k = c := by
  have hm := shift_mul h
  rcases h1 with h1 | h1
  · intro k hk
    have e := Nat.div_add_mod k p
    have := hm (k / p) (k % p) (by rw [Nat.add_comm, e]; exact hk)
    rw [Nat.add_comm, e] at this
    rw [this]
    exact h1 _ (by have := Nat.mod_lt k hp; omega)
  · intro k hk
    -- go to the last period
    have e := Nat.div_add_mod (l - 1 - k) p
    have h3 := Nat.mod_lt (l - 1 - k) hp
    have := hm ((l - 1 - k) / p) k (by omega)
    rw [← this]
    have h4 : s ≤ k + p * ((l - 1 - k) / p) := by omega
    have := h1 (k + p * ((l - 1 - k) / p) - s) (by omega)
    rwa [Nat.sub_add_cancel h4] at this

/-- `1 / (q ^ p - 1)`. -/
noncomputable def up (q p : ℕ) : ℝ := ((q:ℝ)⁻¹) ^ p / (1 - ((q:ℝ)⁻¹) ^ p)

omit [NeZero q] in
theorem up_tendsto (hq : 2 ≤ q) {p : ℕ} (hp : 0 < p) :
    Tendsto (fun l => ∑ s ∈ range l, if 0 < s ∧ p ∣ s then ((q:ℝ)⁻¹) ^ s else 0) atTop (𝓝 (up q p)) := by
  obtain ⟨h0, h1⟩ := inv_bounds hq
  have h2 : ((q:ℝ)⁻¹) ^ p < 1 := pow_lt_one₀ h0.le (by linarith) hp.ne'
  have h3 := (hasSum_geometric_of_lt_one (by positivity) h2).mul_left (((q:ℝ)⁻¹) ^ p)
  have hinj : Function.Injective fun k : ℕ => p * (k + 1) := fun a b h => by
    have := Nat.eq_of_mul_eq_mul_left hp h; omega
  refine HasSum.tendsto_sum_nat ((hinj.hasSum_iff fun s hs => ?_).1 ?_)
  · rw [if_neg]; rintro ⟨h4, k, rfl⟩
    have : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at h4
    exact hs ⟨k - 1, by simp only; rw [Nat.sub_add_cancel this]⟩
  · rw [up, div_eq_mul_inv]
    refine h3.congr_fun fun k => ?_
    simp only [Function.comp]
    rw [if_pos ⟨by positivity, dvd_mul_right _ _⟩, ← pow_mul, ← pow_add]; congr 1; ring

theorem period_vv (hq : 2 ≤ q) {p : ℕ} (hp : MinPeriod l A p) (hpl : p ≤ l) :
    |vv l A A - ∑ s ∈ range l, if 0 < s ∧ p ∣ s then ((q:ℝ)⁻¹) ^ s else 0| ≤ (1 / 2) ^ (l - p) := by
  classical
  have h0 := (inv_bounds hq).1
  rw [vv, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s hs => ?_).trans (pow_tail hq l (l - p)))
  have hs := mem_range.1 hs
  have hpw : 0 ≤ ((q:ℝ)⁻¹) ^ s := by positivity
  by_cases h1 : l - p < s
  · rw [if_pos h1]; split_ifs <;> simp [abs_of_nonneg hpw, hpw]
  · have := short_periods hp (s := s) (by omega)
    rw [if_neg h1]; simp [this]

theorem period_cross (hq : 2 ≤ q) {p : ℕ} (hp : 0 < p) (h : Shift l A A p) (hpl : p ≤ l) (hB : ∀ i < l, B i = c) (hAB : ∃ i < l, A i ≠ c) :
    vv l B A ≤ (1 / 2) ^ (l - p) ∧ vv l A B ≤ (1 / 2) ^ (l - p) := by
  obtain ⟨i, hi, hA⟩ := hAB
  constructor <;> refine vv_le_tail hq fun s h0 h1 h2 => ?_ <;> by_contra hc
  · exact hA (period_const hp h (s := s) (by omega) (Or.inl ((shift_BA hB s).1 h2)) i hi)
  · exact hA (period_const hp h (s := s) (by omega) (Or.inr ((shift_AB hB s).1 h2)) i hi)

end LittExact
