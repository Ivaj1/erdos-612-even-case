import CascadeCuts
namespace E612.Lane.Cascade
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W A : Int}

variable {c : Cuts}
theorem checks (hr : 500≤r) (z : Near r c) (h : 1≤H) (u : H≤6)
    (a : 16*n=11*(3*r-1)+1-3*H-2*D c) :
    0≤n ∧ 11*(3*r-1)+1-H-(D c+H)≤(2*r-H)*17 ∧
    1-11+(2*17+1-3*11)*n-2*gain c<0 := by
  unfold Near at z;unfold D at a ⊢;unfold gain;omega

end E612.Lane.Cascade
