import ConvexPentagons.Program
/-! Runs parts of the search with the compiled program: `lake exe pentagons T N k m lo hi threads`. -/
open ConvexPentagons

/-- Runs the parts `lo, …, hi - 1` of `m` from the configurations with `k + 3` points, `w` at a time.
Each line is the value of `part T N k m i`, with the configurations of `grown T N k` computed once. -/
def runParts (T N k m lo hi w : Nat) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let say (s : String) : IO Unit := do IO.println s!"{s} {(← IO.monoMsNow) - t0} ms"; (← IO.getStdout).flush
  let x := grown T N k
  say s!"base {x.list.size} {x.ok}"
  if !x.ok then return 1
  let next ← IO.mkRef lo
  let bad ← IO.mkRef false
  let work : IO Unit := do
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      if i ≥ hi then break
      let r := search T N (N - (k + 3)) (block m i x.list)
      if !r then bad.set true
      say s!"part {i} of {m} {r}"
  let ts ← (List.range w).mapM fun _ => IO.asTask work .dedicated
  for t in ts do
    match ← IO.wait t with
    | .ok _ => pure ()
    | .error e => throw e
  return if ← bad.get then 1 else 0

def main (args : List String) : IO UInt32 := do
  match args.mapM String.toNat? with
  | some [T, N, k, m, lo, hi, w] => runParts T N k m lo hi (max w 1)
  | _ => IO.eprintln "usage: pentagons T N k m lo hi threads"; return 2
