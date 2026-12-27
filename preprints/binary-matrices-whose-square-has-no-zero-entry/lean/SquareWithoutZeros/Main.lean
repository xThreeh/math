import SquareWithoutZeros.Program

/-! The program of `SquareWithoutZeros.Program`, run for the orders up to the one given (7 by default).
`SquareWithoutZeros.values` proves that the table is correct if every `total m` printed equals the table. -/

open SquareWithoutZeros

def main (args : List String) : IO Unit := do
  let top := ((args.head?.bind String.toNat?).getD 7) - 1
  let mut ok := true
  for x in table do
    if x.1 ≤ top then
      let t0 ← IO.monoMsNow
      let a := total x.1
      ok := ok && a == x.2
      IO.println s!"{x.1 + 1} {a} {(← IO.monoMsNow) - t0} ms"
      (← IO.getStdout).flush
  IO.println s!"every value equals the table: {ok}"
