import DeltaIsland
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


set_option maxRecDepth 8000
theorem fixed9 (ht : 58≤t) : island 9 t 4 1 6 5 (-1) := by
  unfold island Cap test
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals try omega
  all_goals
    let P:=(26*t+15)/17
    rcases (show 2*P-3*t=4 ∨ 2*P-3*t=5 ∨ 2*P-3*t=6 ∨ 7≤2*P-3*t by unfold P;omega) with d|d|d|d
    all_goals unfold P at d
  all_goals try omega
  all_goals grind -ring (liaSteps := 35000)

end E612.Delta
