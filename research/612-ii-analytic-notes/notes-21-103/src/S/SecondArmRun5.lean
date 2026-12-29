import SecondArmRun4
namespace E612.Lane.SecondArm
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W A : Int}

variable {c : Cuts}

theorem row17 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X16 c H) (B16 c H) (X17 c H) (B17 c H) ((c.c17-c.c16)*(7+19+4-3*11)) := by
  unfold Near at z
  unfold X16 B16 X17 B17
  apply series (p:=7) (q:=19) (w:=4) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row18 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X17 c H) (B17 c H) (X18 c H) (B18 c H) ((c.c18-c.c17)*(6+20+4-3*11)) := by
  unfold Near at z
  unfold X17 B17 X18 B18
  apply series (p:=6) (q:=20) (w:=4) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row19 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X18 c H) (B18 c H) (X19 c H) (B19 c H) ((c.c19-c.c18)*(6+19+5-3*11)) := by
  unfold Near at z
  unfold X18 B18 X19 B19
  apply series (p:=6) (q:=19) (w:=5) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row20 (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16) :
    Walk r 11 (X19 c H) (B19 c H) (X20 c H) (B20 c H) ((c.c20-c.c19)*(5+20+5-3*11)) := by
  unfold Near at z
  unfold X19 B19 X20 B20
  apply series (p:=5) (q:=20) (w:=5) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega


end E612.Lane.SecondArm
