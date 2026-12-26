import KimberlingHardCount.Rule

/-!
# A start with an even number of written numbers that never writes 2 nor the odd numbers from 5 on

The start is 1 eight times, 3 six times, 4 three times and 6 once: eighteen numbers. The state has a closed form.
-/

open Finset

namespace HardCount

/-- The state after `t` steps. -/
def wave (t v : ℕ) : ℕ :=
  if v = 1 then 2 * t + 8
  else if v = 3 then 2 * t + 6
  else if v = 2 * t + 6 then 1
  else if v = 2 * t + 4 then 3
  else if v % 2 = 0 ∧ 4 ≤ v ∧ v ≤ 2 * t + 2 then 2 * t + 6 - v
  else 0

theorem wave_ne_zero (t v : ℕ) : wave t v ≠ 0 ↔ v = 1 ∨ v = 3 ∨ (v % 2 = 0 ∧ 4 ≤ v ∧ v ≤ 2 * t + 6) := by
  unfold wave
  split_ifs <;> omega

/-- The start. -/
def start (v : ℕ) : ℕ := if v = 1 then 8 else if v = 3 then 6 else if v = 4 then 3 else if v = 6 then 1 else 0

theorem wave_zero (v : ℕ) : wave 0 v = start v := by
  unfold wave start
  split_ifs <;> omega

/-- The closed form follows the rule. -/
theorem step_wave (t : ℕ) (c : ℕ →₀ ℕ) (hc : ∀ v, c v = wave t v) (v : ℕ) : step c v = wave (t + 1) v := by
  have hs : ∀ w, w ∈ c.support ↔ (w = 1 ∨ w = 3 ∨ (w % 2 = 0 ∧ 4 ≤ w ∧ w ≤ 2 * t + 6)) := by
    intro w
    rw [Finsupp.mem_support_iff, hc, wave_ne_zero]
  have key : #{w ∈ c.support | c w = v} =
      if v = 1 ∨ v = 3 ∨ (v % 2 = 0 ∧ 4 ≤ v ∧ v ≤ 2 * t + 2) ∨ v = 2 * t + 6 ∨ v = 2 * t + 8 then 1 else 0 := by
    split_ifs with h
    · rw [card_eq_one]
      refine ⟨if v = 1 then 2 * t + 6 else if v = 3 then 2 * t + 4 else if v = 2 * t + 8 then 1
        else if v = 2 * t + 6 then 3 else 2 * t + 6 - v, ?_⟩
      ext w
      rw [mem_filter, hs, hc, mem_singleton]
      unfold wave
      split_ifs <;> omega
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro w hw
      rw [hs] at hw
      rw [hc]
      unfold wave
      split_ifs <;> omega
  unfold step
  rw [key]
  simp only [hs, hc]
  unfold wave
  split_ifs <;> omega

/-- Any run from this start follows the closed form. -/
theorem run_eq_wave (c : ℕ → ℕ →₀ ℕ) (h0 : ∀ v, c 0 v = start v)
    (hstep : ∀ t v, c (t + 1) v = step (c t) v) (t v : ℕ) : c t v = wave t v := by
  induction t generalizing v with
  | zero => rw [h0, wave_zero]
  | succ t ih => rw [hstep, step_wave t (c t) ih]

/-- From this start neither 2 nor any odd number greater than 3 is ever written. -/
theorem never_written (c : ℕ → ℕ →₀ ℕ) (h0 : ∀ v, c 0 v = start v)
    (hstep : ∀ t v, c (t + 1) v = step (c t) v) (t v : ℕ) (hv : v = 2 ∨ (v % 2 = 1 ∧ 3 < v)) : c t v = 0 := by
  rw [run_eq_wave c h0 hstep]
  unfold wave
  split_ifs <;> omega

/-- The start has eighteen numbers, an even total. -/
theorem start_total : ∑ v ∈ range 7, start v = 18 := by decide

/-- Such a run exists. -/
theorem wave_run_exists : ∃ c : ℕ → ℕ →₀ ℕ, (∀ v, c 0 v = start v) ∧ ∀ t v, c (t + 1) v = step (c t) v := by
  have fin : ∀ t, ∀ v, wave t v ≠ 0 → v ∈ range (2 * t + 7) := by
    intro t v h
    rw [wave_ne_zero] at h
    rw [mem_range]
    omega
  refine ⟨fun t => Finsupp.onFinset (range (2 * t + 7)) (wave t) (fin t), fun v => ?_, fun t v => ?_⟩
  · rw [Finsupp.onFinset_apply, wave_zero]
  · rw [step_wave t _ (fun w => Finsupp.onFinset_apply), Finsupp.onFinset_apply]

end HardCount

#print axioms HardCount.never_written
#print axioms HardCount.wave_run_exists
