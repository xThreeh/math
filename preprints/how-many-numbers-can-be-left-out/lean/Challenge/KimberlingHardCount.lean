import Mathlib

section

open Finset

namespace HardCount

/-- One step of the procedure. -/
def step (c : ℕ →₀ ℕ) : ℕ → ℕ :=
  fun v => c v + (if v ∈ c.support then 1 else 0) + #{w ∈ c.support | c w = v}

end HardCount

end

section

open Finset

namespace HardCount

variable {c : ℕ → ℕ →₀ ℕ}

/-- No count passes over a written number at step `t`. -/
def NoPass (c : ℕ → ℕ →₀ ℕ) (t : ℕ) : Prop :=
  ∀ v, ∀ u ∈ (c (t + 1)).support, c t v < u → c (t + 1) v ≤ u

/-- The largest count. -/
def top (c : ℕ → ℕ →₀ ℕ) (t : ℕ) : ℕ := (c t).support.sup (c t)

/-- The same from any step on: if no written number is passed over from step `s` on, at most `k + s` numbers are
written at step `s`. -/
theorem card_le_of_noPass_from (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v)
    (h0 : c 0 0 = 0) {k : ℕ} (hk : ∀ v, c 0 v ≤ k + #{w ∈ (c 0).support | v < c 0 w}) {s : ℕ}
    (hnew : ∀ u ∈ (c s).support, u < top c s) (hp : ∀ t ≥ s, NoPass c t) : #(c s).support ≤ k + s := by
  sorry

/-- If no written number is passed over any more, from some step on exactly one new number is written per step. -/
theorem one_new_of_noPass (hne : (c 0).support.Nonempty) (h : ∀ t v, c (t + 1) v = step (c t) v) (h0 : c 0 0 = 0)
    (hnew : ∀ u ∈ (c 0).support, u < top c 0) (hp : ∃ s, ∀ t ≥ s, NoPass c t) :
    ∃ T, ∀ t ≥ T, #(c (t + 1)).support = #(c t).support + 1 := by
  sorry

/-- In a run that starts from a single 1, written numbers are passed over at infinitely many steps. -/
theorem passes_for_ever (hc : c 0 = Finsupp.single 1 1) (h : ∀ t v, c (t + 1) v = step (c t) v) (s : ℕ) :
    ∃ t ≥ s, ¬ NoPass c t := by
  sorry

/-- Such a run exists. -/
theorem run_from_one_exists : ∃ c : ℕ → ℕ →₀ ℕ, c 0 = Finsupp.single 1 1 ∧ ∀ t v, c (t + 1) v = step (c t) v := by
  sorry

end HardCount

end

section

open Finset

namespace HardCount

variable {c : ℕ → ℕ →₀ ℕ}

/-- The positive integers below the largest count that are still unwritten. -/
def missing (c : ℕ → ℕ →₀ ℕ) (t : ℕ) : Finset ℕ := Ico 1 (top c t) \ (c t).support

/-- From a single 1, at most `t` integers below the largest count of step `t` are unwritten at that step. -/
theorem card_missing_le (hc : c 0 = Finsupp.single 1 1) (h : ∀ t v, c (t + 1) v = step (c t) v) (t : ℕ) :
    #(missing c t) ≤ t := by
  sorry

open Classical in
/-- At most `t` integers below the largest count of step `t` are never written. -/
theorem card_never_le (hc : c 0 = Finsupp.single 1 1) (h : ∀ t v, c (t + 1) v = step (c t) v) (t : ℕ) :
    #{u ∈ Ico 1 (top c t) | ∀ s, u ∉ (c s).support} ≤ t := by
  sorry

open Classical in
/-- If the largest count outgrows every multiple of the time, the numbers never written have lower density zero. -/
theorem never_sparse (hc : c 0 = Finsupp.single 1 1) (h : ∀ t v, c (t + 1) v = step (c t) v)
    (hfast : ∀ C, ∃ t, C * (t + 1) ≤ top c t) (C N : ℕ) :
    ∃ n ≥ N, C * #{u ∈ Icc 1 n | ∀ s, u ∉ (c s).support} ≤ n := by
  sorry

end HardCount

end

section

open Finset

namespace HardCount

/-- From 1, 1, 1, 1, 2 no odd number greater than 1 is ever written. -/
theorem odd_never_written (c : ℕ → ℕ →₀ ℕ) (h0 : ∀ v, c 0 v = if v = 1 then 4 else if v = 2 then 1 else 0)
    (hstep : ∀ t v, c (t + 1) v = step (c t) v) (t v : ℕ) (hv : v % 2 = 1) (h1 : v ≠ 1) : c t v = 0 := by
  sorry

/-- Such a run exists. -/
theorem run_exists : ∃ c : ℕ → ℕ →₀ ℕ, (∀ v, c 0 v = if v = 1 then 4 else if v = 2 then 1 else 0) ∧
    ∀ t v, c (t + 1) v = step (c t) v := by
  sorry

end HardCount

end

section

open Finset

namespace HardCount

/-- The start. -/
def start (v : ℕ) : ℕ := if v = 1 then 8 else if v = 3 then 6 else if v = 4 then 3 else if v = 6 then 1 else 0

/-- From this start neither 2 nor any odd number greater than 3 is ever written. -/
theorem never_written (c : ℕ → ℕ →₀ ℕ) (h0 : ∀ v, c 0 v = start v)
    (hstep : ∀ t v, c (t + 1) v = step (c t) v) (t v : ℕ) (hv : v = 2 ∨ (v % 2 = 1 ∧ 3 < v)) : c t v = 0 := by
  sorry

/-- Such a run exists. -/
theorem wave_run_exists : ∃ c : ℕ → ℕ →₀ ℕ, (∀ v, c 0 v = start v) ∧ ∀ t v, c (t + 1) v = step (c t) v := by
  sorry

end HardCount

end
