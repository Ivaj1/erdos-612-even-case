import ChannelTenRun3
namespace E612.ChannelTen
open Large Lane
set_option maxHeartbeats 6200000
set_option linter.unusedVariables false
variable {r H n : Int}

theorem ten (hr : 240≤r) : Counter r 10 := by
  obtain ⟨c,z⟩:=pick r
  obtain ⟨H,n,h,u,a⟩:=width r (D c)
  have s : Seat.Setup r 10 15 H (10*(3*r-1)+1-H) := by constructor <;> omega
  obtain ⟨m,v,b⟩:=checks hr z h u a
  have g := (((((((((((row1 hr z h u).join (row2 hr z h u)).join (row3 hr z h u)).join (row4 hr z h u)).join (row5 hr z h u)).join (row6 hr z h u)).join (row7 hr z h u)).join (row8 hr z h u)).join (row9 hr z h u)).join (row10 hr z h u)).join (row11 hr z h u)).join (row12 hr z h u)
  apply Lane.close (x:=X12 c H) (D:=D c) s m (by omega) v b
  have e : D c+H=X0 c H := by unfold D X0;omega
  rw [e]
  rw [show B12 c H=X12 c H by rfl] at g
  rw [show -gain c=(-c.z1+c.z12)*(11+17+1-3*10)+(c.z1-c.z2-2*c.z3+2*c.z12)*(12+16+1-3*10)+(c.z2+c.z3-2*c.z12)*(10+17+1-3*10)+(c.z2+2*c.z3-c.z4)*(11+16+2-3*10)+(-c.z2-c.z3+c.z4-c.z5)*(9+17+2-3*10)+(c.z5-c.z6)*(8+17+3-3*10)+(c.z6-c.z7)*(7+17+3-3*10)+(c.z7-c.z8)*(6+18+3-3*10)+(c.z8-c.z9)*(5+19+3-3*10)+(c.z9-c.z10)*(6+17+4-3*10)+(c.z10-c.z11)*(5+18+4-3*10)+(c.z11)*(5+17+5-3*10) by unfold gain;omega]
  exact g

theorem margin {c : Cuts} (z : Near r c) (h : 5≤H)
    (e : 14*n=10*(3*r-1)+1-3*H-2*D c) :
    1530+318*(r-240)+3000*(H-5)≤14000*(9+2*gain c-n) := by
  unfold Near at z;unfold D at e;unfold gain;omega

theorem thirds {c : Cuts} (e : 14*n=10*(3*r-1)+1-3*H-2*D c) :
    (9+2*gain c-n)%3=0 := by
  unfold D at e;unfold gain;omega

end E612.ChannelTen
