import OddReduced

/-! Run with r and t to read an explicit verdict. With no arguments export
[rank, [multipliers]] lines. The first 1012 ranks and the edges of the last
three transitions suffice by E612.Odd.Reduced.mem_pending. No call to the general search is required. -/
open E612.Odd.Reduced

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    for r in [13:1025] do
      IO.println s!"[{r},{E612.Odd.Reduced.pending r}]"
    for r in [3261,3262,1799401,1799402,37475204,37475205] do
      IO.println s!"[{r},{E612.Odd.Reduced.pending r}]"
    return 0
  | [a] =>
    if let some r := a.toNat? then
      if 2 ≤ r then
        IO.println s!"[{r},{E612.Odd.Reduced.pending r}]"
        return 0
  | [a,b] =>
    if let (some r,some t) := (a.toNat?,b.toNat?) then
      if 2 ≤ r ∧ 0 < t then
        let msg := match verdict r t with
          | some true => "true"
          | some false => "false"
          | none => "unevaluated"
        IO.println s!"r={r} t={t} d={t*(3*r-1)} {msg}"
        return 0
  | _ => pure ()
  IO.eprintln "Usage: lake env lean --run ExportReduced.lean [r [t]] where r >= 2 and t >= 1"
  return 1
