import HamiltonianPaths.Extension
import Mathlib.Tactic.IntervalCases

/-! # The table of the paper, from the published numbers of digraphs with a Hamiltonian path -/

namespace HamiltonianPaths

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of digraphs without loops on `n` labeled vertices that have a Hamiltonian path, for `2 ≤ n ≤ 7`, as
published in the sequence A326217 of the OEIS (Wiseman 2019; the values for `5 ≤ n ≤ 7` were contributed by
Dobbelaere in 2023). -/
def published : ℕ → ℕ
  | 2 => 3
  | 3 => 48
  | 4 => 3324
  | 5 => 929005
  | 6 => 1014750550
  | 7 => 4305572108670
  | _ => 0

/-- The table of the paper. -/
def table : ℕ → ℕ
  | 2 => 1
  | 3 => 16
  | 4 => 772
  | 5 => 119571
  | 6 => 58991274
  | 7 => 92474402434
  | _ => 0

open Classical in
/-- The table for `2 ≤ n ≤ 7`: if the number of digraphs with a Hamiltonian path is the published one, the number of
those without one is that of the table. -/
theorem values (h2 : 2 ≤ Fintype.card V) (h7 : Fintype.card V ≤ 7)
    (hh : (univ.filter fun A : Finset {x : V × V // x.1 ≠ x.2} =>
      ∃ l, Path (fun u v => ∃ h : u ≠ v, ⟨(u, v), h⟩ ∈ A) univ l).card = published (Fintype.card V)) :
    (univ.filter fun A : Finset {x : V × V // x.1 ≠ x.2} =>
      ¬ ∃ l, Path (fun u v => ∃ h : u ≠ v, ⟨(u, v), h⟩ ∈ A) univ l).card = table (Fintype.card V) := by
  rw [card_no_path, hh]
  generalize Fintype.card V = n at h2 h7
  interval_cases n <;> decide

end HamiltonianPaths
