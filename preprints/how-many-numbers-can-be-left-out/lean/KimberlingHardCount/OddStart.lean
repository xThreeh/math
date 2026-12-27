import KimberlingHardCount.Passing

/-!
# A start of "A Hard Count" that never writes the odd numbers from 3 on

`c v` is the number of times that `v` has been written. One step writes, for every number already written, how many
times it has been written: `c v` grows by one if `v` was already there, and by the number of `w` with `c w = v`.
Starting from 1, 1, 1, 1, 2 the state has a closed form, and only 1 and the even numbers are ever written.
-/

open Finset

namespace HardCount

/-- The state after `t` steps, in closed form: 1 has count `2 t + 4`, `2 (t + 1)` has count 1 and `2 i` has count
`2 (t + 1 - i)` for `1 ≤ i ≤ t`. -/
def phase (t v : ℕ) : ℕ :=
  if v = 1 then 2 * t + 4
  else if v = 2 * (t + 1) then 1
  else if v % 2 = 0 ∧ 0 < v ∧ v ≤ 2 * t then 2 * (t + 1) - v
  else 0

theorem phase_ne_zero (t v : ℕ) : phase t v ≠ 0 ↔ v = 1 ∨ (v % 2 = 0 ∧ 0 < v ∧ v ≤ 2 * (t + 1)) := by
  unfold phase
  split_ifs <;> omega

/-- The start 1, 1, 1, 1, 2. -/
theorem phase_zero (v : ℕ) : phase 0 v = if v = 1 then 4 else if v = 2 then 1 else 0 := by
  unfold phase
  split_ifs <;> omega

/-- The closed form follows the rule. -/
theorem step_phase (t : ℕ) (c : ℕ →₀ ℕ) (hc : ∀ v, c v = phase t v) (v : ℕ) : step c v = phase (t + 1) v := by
  have hs : ∀ w, w ∈ c.support ↔ (w = 1 ∨ (w % 2 = 0 ∧ 0 < w ∧ w ≤ 2 * (t + 1))) := by
    intro w
    rw [Finsupp.mem_support_iff, hc, phase_ne_zero]
  -- the only number whose count is `v`
  have key : #{w ∈ c.support | c w = v} =
      if v = 1 ∨ (v % 2 = 0 ∧ 0 < v ∧ v ≤ 2 * t) ∨ v = 2 * t + 4 then 1 else 0 := by
    split_ifs with h
    · rw [card_eq_one]
      refine ⟨if v = 1 then 2 * (t + 1) else if v = 2 * t + 4 then 1 else 2 * (t + 1) - v, ?_⟩
      ext w
      rw [mem_filter, hs, hc, mem_singleton]
      unfold phase
      split_ifs <;> omega
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro w hw
      rw [hs] at hw
      rw [hc]
      unfold phase
      split_ifs <;> omega
  unfold step
  rw [key]
  simp only [hs, hc]
  unfold phase
  split_ifs <;> omega

/-- Any run of the procedure from 1, 1, 1, 1, 2 follows the closed form. -/
theorem run_eq_phase (c : ℕ → ℕ →₀ ℕ) (h0 : ∀ v, c 0 v = if v = 1 then 4 else if v = 2 then 1 else 0)
    (hstep : ∀ t v, c (t + 1) v = step (c t) v) (t v : ℕ) : c t v = phase t v := by
  induction t generalizing v with
  | zero => rw [h0, phase_zero]
  | succ t ih => rw [hstep, step_phase t (c t) ih]

/-- From 1, 1, 1, 1, 2 no odd number greater than 1 is ever written. -/
theorem odd_never_written (c : ℕ → ℕ →₀ ℕ) (h0 : ∀ v, c 0 v = if v = 1 then 4 else if v = 2 then 1 else 0)
    (hstep : ∀ t v, c (t + 1) v = step (c t) v) (t v : ℕ) (hv : v % 2 = 1) (h1 : v ≠ 1) : c t v = 0 := by
  rw [run_eq_phase c h0 hstep]
  unfold phase
  split_ifs <;> omega

/-- Such a run exists. -/
theorem run_exists : ∃ c : ℕ → ℕ →₀ ℕ, (∀ v, c 0 v = if v = 1 then 4 else if v = 2 then 1 else 0) ∧
    ∀ t v, c (t + 1) v = step (c t) v := by
  have fin : ∀ t, ∀ v, phase t v ≠ 0 → v ∈ range (2 * t + 3) := by
    intro t v h
    rw [phase_ne_zero] at h
    rw [mem_range]
    omega
  refine ⟨fun t => Finsupp.onFinset (range (2 * t + 3)) (phase t) (fin t), fun v => ?_, fun t v => ?_⟩
  · rw [Finsupp.onFinset_apply, phase_zero]
  · rw [step_phase t _ (fun w => Finsupp.onFinset_apply), Finsupp.onFinset_apply]

end HardCount

#print axioms HardCount.odd_never_written
#print axioms HardCount.run_exists
