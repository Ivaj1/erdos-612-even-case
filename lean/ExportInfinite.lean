import OddInfinite

/-! Run with r and t to read an explicit verdict. With no arguments export
[rank, [multipliers]] lines. The first 1012 ranks and the edges of the last
three transitions suffice by E612.Odd.Ranges.medium_pending. No call to the general search is required. -/
open E612.Odd.Ranges

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    for r in [13:1025] do
      IO.println s!"[{r},{E612.Odd.Ranges.pending r}]"
    for r in [3261,3262,22746249319416,22746249319417,553313207425536,553313207425537] do
      IO.println s!"[{r},{E612.Odd.Ranges.pending r}]"
    return 0
  | [a] =>
    if let some r := a.toNat? then
      if 2 ≤ r then
        IO.println s!"[{r},{E612.Odd.Ranges.pending r}]"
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
  IO.eprintln "Usage: lake env lean --run ExportInfinite.lean [r [t]] where r >= 2 and t >= 1"
  return 1
