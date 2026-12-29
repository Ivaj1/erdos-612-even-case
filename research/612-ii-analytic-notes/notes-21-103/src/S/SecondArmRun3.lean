import SecondArmRun2
namespace E612.Lane.SecondArm
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W A : Int}

variable {c : Cuts}

theorem row9 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X8 c H) (B8 c H) (X9 c H) (B9 c H) ((c.c9-c.c8)*(12+18+2-3*11)) := by
  unfold Near at z
  unfold X8 B8 X9 B9
  apply series (p:=12) (q:=18) (w:=2) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row10 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X9 c H) (B9 c H) (X10 c H) (B10 c H) ((c.c10-c.c9)*(11+18+2-3*11)) := by
  unfold Near at z
  unfold X9 B9 X10 B10
  apply series (p:=11) (q:=18) (w:=2) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row11 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X10 c H) (B10 c H) (X11 c H) (B11 c H) ((c.c11-c.c10)*(10+19+2-3*11)) := by
  unfold Near at z
  unfold X10 B10 X11 B11
  apply series (p:=10) (q:=19) (w:=2) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row12 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X11 c H) (B11 c H) (X12 c H) (B12 c H) ((c.c12-c.c11)*(9+19+2-3*11)) := by
  unfold Near at z
  unfold X11 B11 X12 B12
  apply series (p:=9) (q:=19) (w:=2) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega


end E612.Lane.SecondArm
