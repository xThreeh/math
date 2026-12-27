import ConnectedGraphicalPartitions.Table
import DegreesWithLoops.Table
import LoopGraphs.Table
import ForcedSplits.Table

/-! Runs the programs `check` of the four tables: `lake exe partition_values check NAME K` runs `check K` of the table
`NAME`, one of `connected`, `loops`, `connected-loops`, `forced`. `lake exe partition_values count NAME N` prints the
counts up to `N`. -/

def runCheck (name : String) (check : Nat → Bool) (k : Nat) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let r := check k
  IO.println s!"{name}: check {k} = {r}, {(← IO.monoMsNow) - t0} ms"
  return if r then 0 else 1

def printCounts (count : Nat → Nat) (top : Nat) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  for n in List.range (top + 1) do
    IO.println s!"{n} {count n} {(← IO.monoMsNow) - t0} ms"
    (← IO.getStdout).flush
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [what, name, k] =>
    match k.toNat?, what, name with
    | some k, "check", "connected" => runCheck name ConnectedGraphicalPartitions.check k
    | some k, "check", "loops" => runCheck name DegreesWithLoops.check k
    | some k, "check", "connected-loops" => runCheck name LoopGraphs.check k
    | some k, "check", "forced" => runCheck name ForcedSplits.check k
    | some t, "count", "connected" => printCounts ConnectedGraphicalPartitions.count t
    | some t, "count", "loops" => printCounts DegreesWithLoops.count t
    | some t, "count", "connected-loops" => printCounts LoopGraphs.count t
    | some t, "count", "forced" => printCounts ForcedSplits.count t
    | _, _, _ => usage
  | _ => usage
where usage : IO UInt32 := do
  IO.eprintln "usage: partition_values check|count connected|loops|connected-loops|forced K"; return 2
