import AttackingKings.Program

/-! The program of `AttackingKings.Program`, run for `n ≤ 16`. `AttackingKings.table_of_check` proves that the table
is correct if `check` is `true`. -/

open AttackingKings

def main : IO Unit := do
  for n in [1:17] do
    let t0 ← IO.monoMsNow
    let a := run n (n * n)
    let c := (List.range 5).map fun j => total (fun m => val a m j) (2 ^ (n + 1))
    IO.println s!"{n} {c} {(← IO.monoMsNow) - t0} ms"
  IO.println s!"check = {check}"
