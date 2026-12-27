import Mathlib.Tactic.IntervalCases
import OneTriangle.Isolated
import OneTriangle.Outside

/-! # The table of the paper, from the published numbers of graphs without isolated vertices -/

namespace OneTriangle

open Finset

/-- The number of graphs on `k` labeled vertices with exactly one triangle and no isolated vertex, for `k ≤ 14`, as
published in the sequence A372171 of the OEIS (Wiseman 2024; the values for `11 ≤ k ≤ 14` were contributed by
Jovovic in 2026). -/
def published : ℕ → ℕ
  | 3 => 1
  | 4 => 12
  | 5 => 220
  | 6 => 5460
  | 7 => 191975
  | 8 => 9596160
  | 9 => 683389812
  | 10 => 69270116040
  | 11 => 9971744070090
  | 12 => 2032431646485900
  | 13 => 584437846186489438
  | 14 => 236192495624151891552
  | _ => 0

/-- The table of the paper. -/
def table : ℕ → ℕ
  | 3 => 1
  | 4 => 16
  | 5 => 290
  | 6 => 6980
  | 7 => 235270
  | 8 => 11298056
  | 9 => 777154308
  | 10 => 76560083040
  | 11 => 10772951132625
  | 12 => 2156819656113100
  | 13 => 611657566194524564
  | 14 => 244563277202460008884
  | _ => 0

/-- The table for `n ≤ 14`: if the numbers of graphs with exactly one triangle and no isolated vertex on `k ≤ n`
vertices are the published ones, the number of graphs on `n` vertices with exactly one triangle is that of the table. -/
theorem values (n : ℕ) (hn : n ≤ 14) (hc : ∀ k ≤ n, c 1 (Fin k) = published k) : a 1 (Fin n) = table n := by
  rw [binomial, Fintype.card_fin, sum_congr rfl fun k hk => by rw [hc k (by simp at hk; omega)]]
  interval_cases n <;> decide

end OneTriangle
