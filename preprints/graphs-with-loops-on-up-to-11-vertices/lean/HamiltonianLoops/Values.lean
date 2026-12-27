import Mathlib.Tactic.IntervalCases
import HamiltonianLoops.Count
import HamiltonianLoops.Extension

/-! # The table of the paper, from the published values of `h(n)` -/

namespace HamiltonianLoops

variable {V : Type*} [Fintype V]

/-- The number of Hamiltonian simple graphs on `n` labeled vertices for `2 ≤ n ≤ 11`, as published in the sequence
A326208 of the OEIS (Wiseman 2019; the values for `7 ≤ n ≤ 11` were contributed by Hüffner). -/
def published : ℕ → ℕ
  | 2 => 0
  | 3 => 1
  | 4 => 10
  | 5 => 218
  | 6 => 10078
  | 7 => 896756
  | 8 => 151676112
  | 9 => 47754337568
  | 10 => 28229412456056
  | 11 => 31665593711174080
  | _ => 0

/-- The column `H(n)` of the table. -/
def tableH : ℕ → ℕ
  | 2 => 0
  | 3 => 8
  | 4 => 160
  | 5 => 6976
  | 6 => 644992
  | 7 => 114784768
  | 8 => 38829084672
  | 9 => 24450220834816
  | 10 => 28906918355001344
  | 11 => 64851135920484515840
  | _ => 0

/-- The column `N(n)` of the table. -/
def tableN : ℕ → ℕ
  | 2 => 8
  | 3 => 56
  | 4 => 864
  | 5 => 25792
  | 6 => 1452160
  | 7 => 153650688
  | 8 => 29890392064
  | 9 => 10734151254016
  | 10 => 7121878663962624
  | 11 => 8935840374353690624
  | _ => 0

open Classical in
/-- The table for `2 ≤ n ≤ 11`: if the number of Hamiltonian simple graphs is the published one, the numbers of
Hamiltonian and non-Hamiltonian graphs with loops are those of the table. -/
theorem table (h2 : 2 ≤ Fintype.card V) (h11 : Fintype.card V ≤ 11)
    (hh : Fintype.card {G : SimpleGraph V // Hamiltonian G.Adj} = published (Fintype.card V)) :
    Fintype.card {M : {M : V → V → Prop // ∀ i j, M i j → M j i} // Hamiltonian M.1} = tableH (Fintype.card V) ∧
    Fintype.card {M : {M : V → V → Prop // ∀ i j, M i j → M j i} // ¬ Hamiltonian M.1} =
      tableN (Fintype.card V) := by
  rw [card_hamiltonian h2, card_not_hamiltonian h2, hh]
  generalize Fintype.card V = n at h2 h11
  interval_cases n <;> decide

end HamiltonianLoops
