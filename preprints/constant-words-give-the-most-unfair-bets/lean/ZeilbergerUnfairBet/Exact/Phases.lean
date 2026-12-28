import ZeilbergerUnfairBet.Exact.Nonconst
import ZeilbergerUnfairBet.Exact.Shift
import ZeilbergerUnfairBet.Threshold.Limit

/-!
# The times where the best bet changes, for the limit functions
-/

open MeasureTheory Set Filter Topology

namespace LittExact

open LittThreshold

variable {q : ℕ}

/-- `1 / (q - 1)`. -/
noncomputable def Gq (q : ℕ) : ℝ := 1 / ((q:ℝ) - 1)

/-- The limit function. -/
noncomputable def Jq (q : ℕ) (y : ℝ) : ℝ := gap (Gq q) (1 + Gq q) y

/-- `1 + 1 / q + … + 1 / q ^ j`. -/
noncomputable def En (q j : ℕ) : ℝ := ∑ s ∈ Finset.range (j + 1), ((q:ℝ)⁻¹) ^ s

theorem Gq_pos (hq : 2 ≤ q) : 0 < Gq q := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  exact div_pos one_pos (by linarith)

theorem Gq_le (hq : 2 ≤ q) : Gq q ≤ 1 := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  rw [Gq, div_le_one (by linarith)]; linarith

theorem En_zero (q : ℕ) : En q 0 = 1 := by simp [En]

theorem En_succ (q j : ℕ) : En q (j + 1) = En q j + ((q:ℝ)⁻¹) ^ (j + 1) := by rw [En, Finset.sum_range_succ]; rfl

theorem En_lt (hq : 2 ≤ q) (j : ℕ) : En q j < En q (j + 1) := by
  have := (inv_bounds hq).1
  rw [En_succ]; have : 0 < ((q:ℝ)⁻¹) ^ (j + 1) := by positivity
  linarith

theorem En_strictMono (hq : 2 ≤ q) : StrictMono (En q) := strictMono_nat_of_lt_succ (En_lt hq)

theorem En_one_le (hq : 2 ≤ q) (j : ℕ) : 1 ≤ En q j := by
  rw [← En_zero q]; exact (En_strictMono hq).monotone (Nat.zero_le j)

theorem En_eq (hq : 2 ≤ q) (j : ℕ) : En q j = (1 + Gq q) * (1 - ((q:ℝ)⁻¹) ^ (j + 1)) := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q:ℝ) - 1 ≠ 0 := by linarith
  have h0 : (q:ℝ) ≠ 0 := by linarith
  induction j with
  | zero =>
    rw [En_zero, Gq, zero_add, pow_one]
    have : (1 + 1 / ((q:ℝ) - 1)) = q / (q - 1) := by field_simp; ring
    have h2 : 1 - (q:ℝ)⁻¹ = (q - 1) / q := by field_simp
    rw [this, h2]; field_simp
  | succ j ih => rw [En_succ, ih, Gq, pow_succ _ (j + 1)]; field_simp; ring

theorem En_lt_top (hq : 2 ≤ q) (j : ℕ) : En q j < 1 + Gq q := by
  have h1 := Gq_pos hq
  have h2 := (inv_bounds hq).1
  have h3 : 0 < ((q:ℝ)⁻¹) ^ (j + 1) := by positivity
  rw [En_eq hq]; nlinarith

theorem Jq_shape (hq : 2 ≤ q) : ContinuousOn (Jq q) (Ici 0) ∧ (∀ y, 0 < y → 0 < Jq q y) ∧
    ∃ m, 0 < m ∧ StrictMonoOn (Jq q) (Icc 0 m) ∧ StrictAntiOn (Jq q) (Ici m) ∧
      (∀ y, 0 < y → y < m → 0 < deriv (Jq q) y) ∧ ∀ y, m < y → deriv (Jq q) y < 0 := gap_unimodal (Gq_pos hq) (Gq_le hq)

/-- The point where the function is largest. -/
noncomputable def mode (hq : 2 ≤ q) : ℝ := (Jq_shape hq).2.2.choose

theorem mode_spec (hq : 2 ≤ q) : 0 < mode hq ∧ StrictMonoOn (Jq q) (Icc 0 (mode hq)) ∧ StrictAntiOn (Jq q) (Ici (mode hq)) ∧
      (∀ y, 0 < y → y < mode hq → 0 < deriv (Jq q) y) ∧ ∀ y, mode hq < y → deriv (Jq q) y < 0 := (Jq_shape hq).2.2.choose_spec

/-- `x` is the time where the classes `j` and `j + 1` change. -/
def IsX (q j : ℕ) (x : ℝ) : Prop := 0 < x ∧ Jq q (En q j * x) = Jq q (En q (j + 1) * x)

theorem exists_X (hq : 2 ≤ q) (j : ℕ) : ∃ x, IsX q j x := by
  have h1 := En_one_le hq j
  have h2 := En_lt hq j
  obtain ⟨x, hx, h, -⟩ := exists_thr (G := Gq q) (c := En q (j + 1) / En q j) (Gq_pos hq) (Gq_le hq)
    (by rw [one_lt_div (by linarith)]; exact h2)
  refine ⟨x / En q j, by positivity, ?_⟩
  have e1 : En q j * (x / En q j) = x := by field_simp
  have e2 : En q (j + 1) * (x / En q j) = En q (j + 1) / En q j * x := by ring
  rw [e1, e2]; exact h

/-- The time where the classes `j` and `j + 1` change, divided by `q ^ l`. -/
noncomputable def xq (hq : 2 ≤ q) (j : ℕ) : ℝ := (exists_X hq j).choose

theorem xq_spec (hq : 2 ≤ q) (j : ℕ) : IsX q j (xq hq j) := (exists_X hq j).choose_spec

variable {j : ℕ} {x : ℝ}

theorem IsX.mode (hq : 2 ≤ q) (h : IsX q j x) : En q j * x < mode hq ∧ mode hq < En q (j + 1) * x := by
  obtain ⟨hx, h⟩ := h
  obtain ⟨m0, up, down, -, -⟩ := mode_spec hq
  have h1 := En_one_le hq j
  have h2 : En q j * x < En q (j + 1) * x := by have := En_lt hq j; gcongr
  have h3 : 0 ≤ En q j * x := by positivity
  constructor
  · by_contra hc
    push Not at hc
    exact (down hc (show LittExact.mode hq ≤ _ by linarith) h2).ne' h
  · by_contra hc
    push Not at hc
    exact (up ⟨h3, by linarith⟩ ⟨by linarith, hc⟩ h2).ne h

/-- After the crossing. -/
theorem IsX.after (hq : 2 ≤ q) (h : IsX q j x) {x' z : ℝ} (hx : x < x') (hz : En q (j + 1) * x' ≤ z) : Jq q z < Jq q (En q j * x') := by
  obtain ⟨m1, m2⟩ := h.mode hq
  obtain ⟨hx0, h⟩ := h
  obtain ⟨m0, up, down, -, -⟩ := mode_spec hq
  have h1 := En_one_le hq j
  have h1' := En_one_le hq (j + 1)
  have h2 := En_lt hq j
  have b1 : En q (j + 1) * x < En q (j + 1) * x' := by gcongr
  have b2 : En q j * x < En q j * x' := by gcongr
  have b3 : En q j * x' < En q (j + 1) * x' := by have : 0 < x' := by linarith
                                                  gcongr
  have b0 : 0 ≤ En q j * x := by positivity
  rcases le_total (En q j * x') (LittExact.mode hq) with c | c
  · have a1 := up ⟨b0, m1.le⟩ ⟨by linarith, c⟩ b2
    have a2 := down (show LittExact.mode hq ≤ _ from m2.le) (show LittExact.mode hq ≤ z by linarith) (by linarith)
    linarith
  · exact down c (show LittExact.mode hq ≤ z by linarith) (by linarith)

/-- Before the crossing. -/
theorem IsX.before (hq : 2 ≤ q) (h : IsX q j x) {x' z : ℝ} (hx0 : 0 < x') (hx : x' < x) (hz0 : 0 ≤ z) (hz : z ≤ En q j * x') :
    Jq q z < Jq q (En q (j + 1) * x') := by
  obtain ⟨m1, m2⟩ := h.mode hq
  obtain ⟨hx00, h⟩ := h
  obtain ⟨m0, up, down, -, -⟩ := mode_spec hq
  have h1 := En_one_le hq j
  have h1' := En_one_le hq (j + 1)
  have h2 := En_lt hq j
  have b1 : En q (j + 1) * x' < En q (j + 1) * x := by gcongr
  have b2 : En q j * x' < En q j * x := by gcongr
  have b3 : En q j * x' < En q (j + 1) * x' := by gcongr
  rcases le_total (En q (j + 1) * x') (LittExact.mode hq) with c | c
  · exact up ⟨hz0, by linarith⟩ ⟨by positivity, c⟩ (by linarith)
  · have a1 := down c (show LittExact.mode hq ≤ _ from m2.le) b1
    have a2 := up ⟨hz0, by linarith⟩ ⟨by positivity, m1.le⟩ (by linarith)
    linarith

theorem IsX.unique (hq : 2 ≤ q) {y : ℝ} (h : IsX q j x) (h' : IsX q j y) : x = y := by
  have key : ∀ {a b : ℝ}, IsX q j a → IsX q j b → ¬ a < b := fun {a b} ha hb hab =>
    (ha.after hq hab le_rfl).ne hb.2.symm
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

theorem xq_anti (hq : 2 ≤ q) (j : ℕ) : xq hq (j + 1) < xq hq j := by
  have a := ((xq_spec hq j).mode hq).2
  have b := ((xq_spec hq (j + 1)).mode hq).1
  have := En_one_le hq (j + 1)
  exact lt_of_mul_lt_mul_left (b.trans a) (by linarith)

/-- The limit of the times of the changes: the largest value, for the pairs without overlaps. -/
noncomputable def xtop (hq : 2 ≤ q) : ℝ := mode hq / (1 + Gq q)

theorem xtop_pos (hq : 2 ≤ q) : 0 < xtop hq := by
  have := Gq_pos hq
  exact div_pos (mode_spec hq).1 (by linarith)

theorem xtop_lt (hq : 2 ≤ q) (j : ℕ) : xtop hq < xq hq j := by
  have h1 := Gq_pos hq
  have a := ((xq_spec hq j).mode hq).2
  have h2 := En_lt_top hq (j + 1)
  have h3 := (xq_spec hq j).1
  rw [xtop, div_lt_iff₀ (by linarith)]
  nlinarith

theorem xq_tendsto (hq : 2 ≤ q) : Tendsto (xq hq) atTop (𝓝 (xtop hq)) := by
  have h1 := Gq_pos hq
  obtain ⟨h0, h2⟩ := inv_bounds hq
  have hE : Tendsto (En q) atTop (𝓝 (1 + Gq q)) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le (by linarith : (q:ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)).const_sub 1 |>.const_mul (1 + Gq q)
    simp only [sub_zero, mul_one] at this
    exact this.congr fun j => (En_eq hq j).symm
  have hup : Tendsto (fun j => mode hq / En q j) atTop (𝓝 (xtop hq)) := tendsto_const_nhds.div hE (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun j => (xtop_lt hq j).le) fun j => ?_
  have := En_one_le hq j
  rw [le_div_iff₀ (by linarith), mul_comm]
  exact ((xq_spec hq j).mode hq).1.le

/-- Before all the changes. -/
theorem before_top (hq : 2 ≤ q) {x' z : ℝ} (hx : x' ≤ xtop hq) (hx0 : 0 < x') (hz0 : 0 ≤ z) (hz : z < (1 + Gq q) * x') :
    Jq q z < Jq q ((1 + Gq q) * x') := by
  have h1 := Gq_pos hq
  have : (1 + Gq q) * x' ≤ mode hq := by
    rw [xtop, le_div_iff₀ (by linarith)] at hx; linarith
  exact (mode_spec hq).2.1 ⟨hz0, by linarith⟩ ⟨by positivity, this⟩ hz

/-- The derivative of the difference at the crossing. -/
theorem deriv_pos (hq : 2 ≤ q) (h : IsX q j x) : 0 < En q j * deriv (Jq q) (En q j * x) - En q (j + 1) * deriv (Jq q) (En q (j + 1) * x) := by
  obtain ⟨m1, m2⟩ := h.mode hq
  obtain ⟨-, -, -, d1, d2⟩ := mode_spec hq
  have h1 := En_one_le hq j
  have h2 := En_one_le hq (j + 1)
  have h3 := d1 _ (by have := h.1; positivity) m1
  have h4 := d2 _ m2
  nlinarith

end LittExact
