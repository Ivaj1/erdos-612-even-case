import SecondArmCuts
namespace E612.Lane.SecondArm
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W A : Int}

variable {c : Cuts}

theorem row1 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X0 c H) (B0 c H) (X1 c H) (B1 c H) (c.c1*(16+18+1-3*11)) := by
  unfold Near at z
  unfold X0 B0 X1 B1
  apply series (p:=16) (q:=18) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row2 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X1 c H) (B1 c H) (X2 c H) (B2 c H) ((c.c2-c.c1)*(16+17+1-3*11)) := by
  unfold Near at z
  unfold X1 B1 X2 B2
  apply series (p:=16) (q:=17) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row3 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X2 c H) (B2 c H) (X3 c H) (B3 c H) ((c.c3-c.c2)*(14+18+1-3*11)) := by
  unfold Near at z
  unfold X2 B2 X3 B3
  apply series (p:=14) (q:=18) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row4 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X3 c H) (B3 c H) (X4 c H) (B4 c H) ((c.c4-c.c3)*(15+17+1-3*11)) := by
  unfold Near at z
  unfold X3 B3 X4 B4
  apply series (p:=15) (q:=17) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega


end E612.Lane.SecondArm
