import ChannelTenRun1
namespace E612.ChannelTen
open Large Lane
set_option maxHeartbeats 6200000
set_option linter.unusedVariables false
variable {r H n : Int}

variable {c : Cuts}

theorem row5 (hr : 240≤r) (z : Near r c) (h : 5≤H) (u : H≤17) :
    Walk r 10 (X4 c H) (B4 c H) (X5 c H) (B5 c H) ((-c.z2-c.z3+c.z4-c.z5)*(9+17+2-3*10)) := by
  unfold Near at z
  unfold X4 B4 X5 B5
  apply series (p:=9) (q:=17) (w:=2) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row6 (hr : 240≤r) (z : Near r c) (h : 5≤H) (u : H≤17) :
    Walk r 10 (X5 c H) (B5 c H) (X6 c H) (B6 c H) ((c.z5-c.z6)*(8+17+3-3*10)) := by
  unfold Near at z
  unfold X5 B5 X6 B6
  apply series (p:=8) (q:=17) (w:=3) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row7 (hr : 240≤r) (z : Near r c) (h : 5≤H) (u : H≤17) :
    Walk r 10 (X6 c H) (B6 c H) (X7 c H) (B7 c H) ((c.z6-c.z7)*(7+17+3-3*10)) := by
  unfold Near at z
  unfold X6 B6 X7 B7
  apply series (p:=7) (q:=17) (w:=3) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row8 (hr : 240≤r) (z : Near r c) (h : 5≤H) (u : H≤17) :
    Walk r 10 (X7 c H) (B7 c H) (X8 c H) (B8 c H) ((c.z7-c.z8)*(6+18+3-3*10)) := by
  unfold Near at z
  unfold X7 B7 X8 B8
  apply series (p:=6) (q:=18) (w:=3) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega


end E612.ChannelTen
