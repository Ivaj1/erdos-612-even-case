import DeltaTwin
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


set_option maxRecDepth 8000
theorem twin11 (h : 58≤t) : twin 11 t 8 8 (-2) := by
  unfold twin test
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals try omega
  all_goals grind -ring
end E612.Delta
