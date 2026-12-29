import DeltaTwin
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


set_option maxRecDepth 8000
theorem twin12 (h : 58≤t) : twin 12 t 9 8 (1) := by
  unfold twin test
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals try omega
  all_goals
    let P:= (35 * t + 22) / 23
    rcases (show 2*P-3*t≤3 ∨ 2*P-3*t=4 ∨ 2*P-3*t=5 ∨ 6≤2*P-3*t by omega) with d|d|d|d
    all_goals unfold P at d
    all_goals try omega
    all_goals grind -ring (liaSteps := 35000)
end E612.Delta
