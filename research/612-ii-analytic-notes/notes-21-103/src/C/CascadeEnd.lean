import CascadeRun5
import CascadeChoice
namespace E612.Lane.Cascade
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W A : Int}

theorem eleven (hr : 500≤r) : Counter r 11 := by
  obtain ⟨c,H,n,z,h,u,a⟩ := choose r
  have s : Seat.Setup r 11 17 H (11*(3*r-1)+1-H) := by constructor <;> omega
  obtain ⟨m,v,b⟩ := checks hr z h u a
  have g := (((((((((((((((((((row1 hr z h u).join (row2 hr z h u)).join (row3 hr z h u)).join (row4 hr z h u)).join (row5 hr z h u)).join (row6 hr z h u)).join (row7 hr z h u)).join (row8 hr z h u)).join (row9 hr z h u)).join (row10 hr z h u)).join (row11 hr z h u)).join (row12 hr z h u)).join (row13 hr z h u)).join (row14 hr z h u)).join (row15 hr z h u)).join (row16 hr z h u)).join (row17 hr z h u)).join (row18 hr z h u)).join (row19 hr z h u)).join (row20 hr z h u)
  apply Lane.close (x:=X20 c H) (D:=D c) s m (by omega) v b
  have e : D c+H=X0 c H := by unfold D X0;omega
  rw [e]
  rw [show B20 c H=X20 c H by rfl] at g
  rw [show -gain c=c.c1*(16+18+1-3*11)+(c.c2-c.c1)*(16+17+1-3*11)+(c.c3-c.c2)*(14+18+1-3*11)+(c.c4-c.c3)*(15+17+1-3*11)+(c.c5-c.c4)*(17+16+1-3*11)+(c.c6-c.c5)*(18+16+1-3*11)+(c.c7-c.c6)*(15+17+1-3*11)+(c.c8-c.c7)*(13+18+1-3*11)+(c.c9-c.c8)*(12+18+2-3*11)+(c.c10-c.c9)*(11+18+2-3*11)+(c.c11-c.c10)*(10+19+2-3*11)+(c.c12-c.c11)*(9+19+2-3*11)+(c.c13-c.c12)*(8+20+2-3*11)+(c.c14-c.c13)*(10+18+3-3*11)+(c.c15-c.c14)*(8+19+3-3*11)+(c.c16-c.c15)*(9+18+4-3*11)+(c.c17-c.c16)*(7+19+4-3*11)+(c.c18-c.c17)*(6+20+4-3*11)+(c.c19-c.c18)*(6+19+5-3*11)+(c.c20-c.c19)*(5+20+5-3*11) by unfold gain;omega]
  exact g

end E612.Lane.Cascade
