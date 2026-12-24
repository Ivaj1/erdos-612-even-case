import OddFurther

/-! Run with r and t to read an explicit verdict. With no arguments export
[rank, [multipliers]] lines. The final line extends to every larger rank
by E612.Odd.large_residual. No call to the general search is required. -/
open E612.Odd

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    for r in [13:1025] do
      IO.println s!"[{r},{residual r}]"
    return 0
  | [a,b] =>
    if let (some r,some t) := (a.toNat?,b.toNat?) then
      if 2 ≤ r ∧ 0 < t then
        let msg := match report r t with
          | some true => "true"
          | some false => "false"
          | none => "unevaluated"
        IO.println s!"r={r} t={t} d={t*(3*r-1)} {msg}"
        return 0
  | _ => pure ()
  IO.eprintln "Usage: lake env lean --run ExportResidual.lean [r t] where r >= 2 and t >= 1"
  return 1
