import LaneJoin
namespace E612.ChannelTen
open Large Lane
set_option maxHeartbeats 6200000
set_option linter.unusedVariables false
variable {r H n : Int}

structure Cuts where
  z1 : Int
  z2 : Int
  z3 : Int
  z4 : Int
  z5 : Int
  z6 : Int
  z7 : Int
  z8 : Int
  z9 : Int
  z10 : Int
  z11 : Int
  z12 : Int

def D (c : Cuts) := -3*c.z1+4*c.z4+c.z6+3*c.z7+3*c.z8-6*c.z9+3*c.z10-3*c.z11+14*c.z12
def gain (c : Cuts) := c.z4+c.z6-c.z12
def Near (r : Int) (c : Cuts) : Prop :=
   -500≤1000*c.z1-(270*(r-240)+63267) ∧ 1000*c.z1-(270*(r-240)+63267)≤500 ∧
   -500≤1000*c.z2-(432*(r-240)+97999) ∧ 1000*c.z2-(432*(r-240)+97999)≤500 ∧
   -500≤1000*c.z3-(199*(r-240)+47993) ∧ 1000*c.z3-(199*(r-240)+47993)≤500 ∧
   -500≤1000*c.z4-(806*(r-240)+188332) ∧ 1000*c.z4-(806*(r-240)+188332)≤500 ∧
   -500≤1000*c.z5-(129*(r-240)+30889) ∧ 1000*c.z5-(129*(r-240)+30889)≤500 ∧
   -500≤1000*c.z6-(86*(r-240)+20653) ∧ 1000*c.z6-(86*(r-240)+20653)≤500 ∧
   -500≤1000*c.z7-(75*(r-240)+17984) ∧ 1000*c.z7-(75*(r-240)+17984)≤500 ∧
   -500≤1000*c.z8-(56*(r-240)+13620) ∧ 1000*c.z8-(56*(r-240)+13620)≤500 ∧
   -500≤1000*c.z9-(49*(r-240)+11610) ∧ 1000*c.z9-(49*(r-240)+11610)≤500 ∧
   -500≤1000*c.z10-(33*(r-240)+7926) ∧ 1000*c.z10-(33*(r-240)+7926)≤500 ∧
   -500≤1000*c.z11-(9*(r-240)+2045) ∧ 1000*c.z11-(9*(r-240)+2045)≤500 ∧
   -500≤1000*c.z12-(304*(r-240)+70771) ∧ 1000*c.z12-(304*(r-240)+70771)≤500

def X0 (c : Cuts) (H : Int) := H-3*c.z1+4*c.z4+c.z6+3*c.z7+3*c.z8-6*c.z9+3*c.z10-3*c.z11+14*c.z12
def B0 (c : Cuts) (H : Int) := H
def X1 (c : Cuts) (H : Int) := H+13*c.z1+4*c.z4+c.z6+3*c.z7+3*c.z8-6*c.z9+3*c.z10-3*c.z11-2*c.z12
def B1 (c : Cuts) (H : Int) := H-6*c.z1+6*c.z12
def X2 (c : Cuts) (H : Int) := H-2*c.z1+15*c.z2+30*c.z3+4*c.z4+c.z6+3*c.z7+3*c.z8-6*c.z9+3*c.z10-3*c.z11-32*c.z12
def B2 (c : Cuts) (H : Int) := H-2*c.z1-4*c.z2-8*c.z3+14*c.z12
def X3 (c : Cuts) (H : Int) := H-2*c.z1-c.z2+14*c.z3+4*c.z4+c.z6+3*c.z7+3*c.z8-6*c.z9+3*c.z10-3*c.z11
def B3 (c : Cuts) (H : Int) := H-2*c.z1+3*c.z2-c.z3
def X4 (c : Cuts) (H : Int) := H-2*c.z1-15*c.z2-14*c.z3+18*c.z4+c.z6+3*c.z7+3*c.z8-6*c.z9+3*c.z10-3*c.z11
def B4 (c : Cuts) (H : Int) := H-2*c.z1+8*c.z2+9*c.z3-5*c.z4
def X5 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+15*c.z5+c.z6+3*c.z7+3*c.z8-6*c.z9+3*c.z10-3*c.z11
def B5 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4-8*c.z5
def X6 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5+15*c.z6+3*c.z7+3*c.z8-6*c.z9+3*c.z10-3*c.z11
def B6 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5-9*c.z6
def X7 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5+c.z6+17*c.z7+3*c.z8-6*c.z9+3*c.z10-3*c.z11
def B7 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5+c.z6-10*c.z7
def X8 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5+c.z6+2*c.z7+18*c.z8-6*c.z9+3*c.z10-3*c.z11
def B8 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5+c.z6+2*c.z7-12*c.z8
def X9 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5+c.z6+2*c.z7+2*c.z8+10*c.z9+3*c.z10-3*c.z11
def B9 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5+c.z6+2*c.z7+2*c.z8-14*c.z9
def X10 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5+c.z6+2*c.z7+2*c.z8-3*c.z9+16*c.z10-3*c.z11
def B10 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5+c.z6+2*c.z7+2*c.z8-3*c.z9-11*c.z10
def X11 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5+c.z6+2*c.z7+2*c.z8-3*c.z9+2*c.z10+11*c.z11
def B11 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5+c.z6+2*c.z7+2*c.z8-3*c.z9+2*c.z10-13*c.z11
def X12 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5+c.z6+2*c.z7+2*c.z8-3*c.z9+2*c.z10-c.z11
def B12 (c : Cuts) (H : Int) := H-2*c.z1+c.z3+3*c.z4+c.z5+c.z6+2*c.z7+2*c.z8-3*c.z9+2*c.z10-c.z11

theorem pick (r : Int) : ∃ c : Cuts, Near r c := by
  refine ⟨⟨(270*(r-240)+63267+500)/1000,(432*(r-240)+97999+500)/1000,(199*(r-240)+47993+500)/1000,(806*(r-240)+188332+500)/1000,(129*(r-240)+30889+500)/1000,(86*(r-240)+20653+500)/1000,(75*(r-240)+17984+500)/1000,(56*(r-240)+13620+500)/1000,(49*(r-240)+11610+500)/1000,(33*(r-240)+7926+500)/1000,(9*(r-240)+2045+500)/1000,(304*(r-240)+70771+500)/1000⟩,?_⟩
  unfold Near;dsimp only;omega

theorem width (r v : Int) : ∃ H n : Int, 5≤H ∧ H≤17 ∧ 14*n=10*(3*r-1)+1-3*H-2*v := by
  let H:=5+2*((5*(r+2-v))%7)
  refine ⟨H,(10*(3*r-1)+1-3*H-2*v)/14,?_⟩
  unfold H;omega

variable {c : Cuts}
theorem checks (hr : 240≤r) (z : Near r c) (h : 5≤H) (u : H≤17)
    (e : 14*n=10*(3*r-1)+1-3*H-2*D c) :
    0≤n ∧ 10*(3*r-1)+1-H-(D c+H)≤(2*r-H)*15 ∧
    1-10+(2*15+1-3*10)*n-2*gain c<0 := by
  unfold Near at z;unfold D at e ⊢;unfold gain;omega

end E612.ChannelTen
