import ChannelTenRun2
namespace E612.ChannelTen
open Large Lane
set_option maxHeartbeats 6200000
set_option linter.unusedVariables false
variable {r H n : Int}

variable {c : Cuts}

theorem row9 (hr : 240≤r) (z : Near r c) (h : 5≤H) (u : H≤17) :
    Walk r 10 (X8 c H) (B8 c H) (X9 c H) (B9 c H) ((c.z8-c.z9)*(5+19+3-3*10)) := by
  unfold Near at z
  unfold X8 B8 X9 B9
  apply series (p:=5) (q:=19) (w:=3) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row10 (hr : 240≤r) (z : Near r c) (h : 5≤H) (u : H≤17) :
    Walk r 10 (X9 c H) (B9 c H) (X10 c H) (B10 c H) ((c.z9-c.z10)*(6+17+4-3*10)) := by
  unfold Near at z
  unfold X9 B9 X10 B10
  apply series (p:=6) (q:=17) (w:=4) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row11 (hr : 240≤r) (z : Near r c) (h : 5≤H) (u : H≤17) :
    Walk r 10 (X10 c H) (B10 c H) (X11 c H) (B11 c H) ((c.z10-c.z11)*(5+18+4-3*10)) := by
  unfold Near at z
  unfold X10 B10 X11 B11
  apply series (p:=5) (q:=18) (w:=4) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega

theorem row12 (hr : 240≤r) (z : Near r c) (h : 5≤H) (u : H≤17) :
    Walk r 10 (X11 c H) (B11 c H) (X12 c H) (B12 c H) ((c.z11)*(5+17+5-3*10)) := by
  unfold Near at z
  unfold X11 B11 X12 B12
  apply series (p:=5) (q:=17) (w:=5) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i lo hi
  unfold tests;dsimp only;omega


end E612.ChannelTen
