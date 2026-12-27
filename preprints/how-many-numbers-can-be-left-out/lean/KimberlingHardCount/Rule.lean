import Mathlib

/-!
# The rule of "A Hard Count"

`c v` is the number of times that `v` has been written. One step writes, for every number already written, how many
times it has been written: `c v` grows by one if `v` was already there, and by the number of `w` with `c w = v`.
-/

open Finset

namespace HardCount

/-- One step of the procedure. -/
def step (c : ℕ →₀ ℕ) : ℕ → ℕ :=
  fun v => c v + (if v ∈ c.support then 1 else 0) + #{w ∈ c.support | c w = v}

end HardCount
