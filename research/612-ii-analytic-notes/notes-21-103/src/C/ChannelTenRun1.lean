import ChannelTenCuts
namespace E612.ChannelTen
open Large Lane
set_option maxHeartbeats 6200000
set_option linter.unusedVariables false
variable {r H n : Int}

variable {c : Cuts}

theorem row1 (hr : 240≤r) (z : Near r c) (h : 5≤H) (u : H≤17) :
    Walk r 10 (X0 c H) (B0 c H) (X1 c H) (B1 c H) ((-c.z1+c.z12)*(11+17+1-3*10)) := by
  unfold Near at z
  unfold X0 B0 X1 B1
  apply series (p:=11) (q:=17) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row2 (hr : 240≤r) (z : Near r c) (h : 5≤H) (u : H≤17) :
    Walk r 10 (X1 c H) (B1 c H) (X2 c H) (B2 c H) ((c.z1-c.z2-2*c.z3+2*c.z12)*(12+16+1-3*10)) := by
  unfold Near at z
  unfold X1 B1 X2 B2
  apply series (p:=12) (q:=16) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row3 (hr : 240≤r) (z : Near r c) (h : 5≤H) (u : H≤17) :
    Walk r 10 (X2 c H) (B2 c H) (X3 c H) (B3 c H) ((c.z2+c.z3-2*c.z12)*(10+17+1-3*10)) := by
  unfold Near at z
  unfold X2 B2 X3 B3
  apply series (p:=10) (q:=17) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row4 (hr : 240≤r) (z : Near r c) (h : 5≤H) (u : H≤17) :
    Walk r 10 (X3 c H) (B3 c H) (X4 c H) (B4 c H) ((c.z2+2*c.z3-c.z4)*(11+16+2-3*10)) := by
  unfold Near at z
  unfold X3 B3 X4 B4
  apply series (p:=11) (q:=16) (w:=2) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega


end E612.ChannelTen
