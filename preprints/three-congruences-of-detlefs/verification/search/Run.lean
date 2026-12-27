import DetlefsCongruences.Program
open DetlefsCongruences

/-- `det part i j`: the parts `i ≤ part < j`. `det range lo hi`: `checkFrom hi lo`. `det n k n`: `okN k n`. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["range", lo, hi] =>
    let t ← IO.monoMsNow
    let r := checkFrom hi.toNat! lo.toNat!
    IO.println s!"range {lo} {hi} {r} {(← IO.monoMsNow) - t} ms"
  | ["n", k, n] => IO.println s!"{okN k.toNat! n.toNat!} {primesOf 64 n.toNat!}"
  | ["stride", r, K] =>
    for k in (List.range 100).filter (· % K.toNat! == r.toNat!) do
      let t ← IO.monoMsNow
      let ok := part k
      IO.println s!"part {k} {ok} {(← IO.monoMsNow) - t} ms"
      (← IO.getStdout).flush
  | [_, i, j] =>
    for k in [i.toNat!:j.toNat!] do
      let t ← IO.monoMsNow
      let r := part k
      IO.println s!"part {k} {r} {(← IO.monoMsNow) - t} ms"
      (← IO.getStdout).flush
  | _ => IO.println "det part i j | det range lo hi | det n k n"
