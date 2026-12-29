import SecondArmRun3
namespace E612.Lane.SecondArm
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W A : Int}

variable {c : Cuts}

theorem row13 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X12 c H) (B12 c H) (X13 c H) (B13 c H) ((c.c13-c.c12)*(8+20+2-3*11)) := by
  unfold Near at z
  unfold X12 B12 X13 B13
  apply series (p:=8) (q:=20) (w:=2) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row14 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X13 c H) (B13 c H) (X14 c H) (B14 c H) ((c.c14-c.c13)*(10+18+3-3*11)) := by
  unfold Near at z
  unfold X13 B13 X14 B14
  apply series (p:=10) (q:=18) (w:=3) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row15 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X14 c H) (B14 c H) (X15 c H) (B15 c H) ((c.c15-c.c14)*(8+19+3-3*11)) := by
  unfold Near at z
  unfold X14 B14 X15 B15
  apply series (p:=8) (q:=19) (w:=3) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row16 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X15 c H) (B15 c H) (X16 c H) (B16 c H) ((c.c16-c.c15)*(9+18+4-3*11)) := by
  unfold Near at z
  unfold X15 B15 X16 B16
  apply series (p:=9) (q:=18) (w:=4) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega


end E612.Lane.SecondArm
