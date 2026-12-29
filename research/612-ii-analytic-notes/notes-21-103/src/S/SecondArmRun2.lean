import SecondArmRun1
namespace E612.Lane.SecondArm
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W A : Int}

variable {c : Cuts}

theorem row5 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X4 c H) (B4 c H) (X5 c H) (B5 c H) ((c.c5-c.c4)*(17+16+1-3*11)) := by
  unfold Near at z
  unfold X4 B4 X5 B5
  apply series (p:=17) (q:=16) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row6 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X5 c H) (B5 c H) (X6 c H) (B6 c H) ((c.c6-c.c5)*(18+16+1-3*11)) := by
  unfold Near at z
  unfold X5 B5 X6 B6
  apply series (p:=18) (q:=16) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row7 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X6 c H) (B6 c H) (X7 c H) (B7 c H) ((c.c7-c.c6)*(15+17+1-3*11)) := by
  unfold Near at z
  unfold X6 B6 X7 B7
  apply series (p:=15) (q:=17) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row8 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X7 c H) (B7 c H) (X8 c H) (B8 c H) ((c.c8-c.c7)*(13+18+1-3*11)) := by
  unfold Near at z
  unfold X7 B7 X8 B8
  apply series (p:=13) (q:=18) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega


end E612.Lane.SecondArm
