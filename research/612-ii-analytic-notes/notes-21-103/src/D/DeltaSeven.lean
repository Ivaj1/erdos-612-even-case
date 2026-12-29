import DeltaIsland
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


set_option maxRecDepth 8000
theorem fixed7 (ht : 58≤t) (z : t≠58) : island 7 t 4 1 4 5 (0) := by
  unfold island Cap test
  simp +arith only
  simp only [true_and]
  repeat' constructor
  all_goals try omega
  all_goals grind -ring

theorem patch7 : island 7 58 4 2 4 5 0 := by
  unfold island Cap test
  decide +kernel

end E612.Delta
