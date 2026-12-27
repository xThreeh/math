import GraphicalPartitionsFormula.Table

/-! Runs the program `check`: `lake exe graphical_values K` runs `check K`, the program of Kohnert modulo the prime
number `K` of `moduli`, `0 ≤ K < 29`. -/

def main (args : List String) : IO UInt32 := do
  match args with
  | [k] =>
    match k.toNat? with
    | some k =>
      let t0 ← IO.monoMsNow
      let r := GraphicalPartitionsFormula.Kohnert.check k
      IO.println s!"check {k} = {r}, {(← IO.monoMsNow) - t0} ms"
      return if r then 0 else 1
    | none => usage
  | _ => usage
where usage : IO UInt32 := do
  IO.eprintln "usage: graphical_values K"; return 2
