import LaneJoin
namespace E612.Lane.OddArm
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W A : Int}

structure Cuts where
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  c10 : Int
  c11 : Int
  c12 : Int
  c13 : Int
  c14 : Int
  c15 : Int
  c16 : Int

def D (c : Cuts) := -c.c1+5*c.c2-9*c.c3+4*c.c4-5*c.c5+5*c.c6-9*c.c7-3*c.c8+7*c.c9-4*c.c10+4*c.c11-4*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def gain (c : Cuts) := -c.c1+2*c.c2-3*c.c3+c.c4-2*c.c5+2*c.c6-3*c.c7+c.c9-c.c10+c.c11-c.c12+3*c.c16

def Near (r : Int) (c : Cuts) : Prop :=
  -50000≤100000*c.c1-36014*r ∧ 100000*c.c1-36014*r≤50000 ∧
  -50000≤100000*c.c2-44043*r ∧ 100000*c.c2-44043*r≤50000 ∧
  -50000≤100000*c.c3-49018*r ∧ 100000*c.c3-49018*r≤50000 ∧
  -50000≤100000*c.c4-52811*r ∧ 100000*c.c4-52811*r≤50000 ∧
  -50000≤100000*c.c5-62060*r ∧ 100000*c.c5-62060*r≤50000 ∧
  -50000≤100000*c.c6-64744*r ∧ 100000*c.c6-64744*r≤50000 ∧
  -50000≤100000*c.c7-65926*r ∧ 100000*c.c7-65926*r≤50000 ∧
  -50000≤100000*c.c8-66790*r ∧ 100000*c.c8-66790*r≤50000 ∧
  -50000≤100000*c.c9-67100*r ∧ 100000*c.c9-67100*r≤50000 ∧
  -50000≤100000*c.c10-70770*r ∧ 100000*c.c10-70770*r≤50000 ∧
  -50000≤100000*c.c11-72754*r ∧ 100000*c.c11-72754*r≤50000 ∧
  -50000≤100000*c.c12-75332*r ∧ 100000*c.c12-75332*r≤50000 ∧
  -50000≤100000*c.c13-77941*r ∧ 100000*c.c13-77941*r≤50000 ∧
  -50000≤100000*c.c14-79345*r ∧ 100000*c.c14-79345*r≤50000 ∧
  -50000≤100000*c.c15-82167*r ∧ 100000*c.c15-82167*r≤50000 ∧
  -50000≤100000*c.c16-82793*r ∧ 100000*c.c16-82793*r≤50000

def nearest (r : Int) : Cuts :=
  ⟨(36014*r+50000)/100000,
   (44043*r+50000)/100000,
   (49018*r+50000)/100000,
   (52811*r+50000)/100000,
   (62060*r+50000)/100000,
   (64744*r+50000)/100000,
   (65926*r+50000)/100000,
   (66790*r+50000)/100000,
   (67100*r+50000)/100000,
   (70770*r+50000)/100000,
   (72754*r+50000)/100000,
   (75332*r+50000)/100000,
   (77941*r+50000)/100000,
   (79345*r+50000)/100000,
   (82167*r+50000)/100000,
   (82793*r+50000)/100000⟩

def X0 (c : Cuts) (H : Int) := H-c.c1+5*c.c2-9*c.c3+4*c.c4-5*c.c5+5*c.c6-9*c.c7-3*c.c8+7*c.c9-4*c.c10+4*c.c11-4*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def B0 (_c : Cuts) (H : Int) := H
def X1 (c : Cuts) (H : Int) := H-17*c.c1+5*c.c2-9*c.c3+4*c.c4-5*c.c5+5*c.c6-9*c.c7-3*c.c8+7*c.c9-4*c.c10+4*c.c11-4*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def B1 (c : Cuts) (H : Int) := H+c.c1
def X2 (c : Cuts) (H : Int) := H-c.c1-11*c.c2-9*c.c3+4*c.c4-5*c.c5+5*c.c6-9*c.c7-3*c.c8+7*c.c9-4*c.c10+4*c.c11-4*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def B2 (c : Cuts) (H : Int) := H-c.c1+2*c.c2
def X3 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-24*c.c3+4*c.c4-5*c.c5+5*c.c6-9*c.c7-3*c.c8+7*c.c9-4*c.c10+4*c.c11-4*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def B3 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-2*c.c3
def X4 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3-13*c.c4-5*c.c5+5*c.c6-9*c.c7-3*c.c8+7*c.c9-4*c.c10+4*c.c11-4*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def B4 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+5*c.c4
def X5 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-20*c.c5+5*c.c6-9*c.c7-3*c.c8+7*c.c9-4*c.c10+4*c.c11-4*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def B5 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4+3*c.c5
def X6 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5-11*c.c6-9*c.c7-3*c.c8+7*c.c9-4*c.c10+4*c.c11-4*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def B6 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+7*c.c6
def X7 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-23*c.c7-3*c.c8+7*c.c9-4*c.c10+4*c.c11-4*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def B7 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6+4*c.c7
def X8 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-20*c.c8+7*c.c9-4*c.c10+4*c.c11-4*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def B8 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7+10*c.c8
def X9 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8-11*c.c9-4*c.c10+4*c.c11-4*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def B9 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+12*c.c9
def X10 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9-19*c.c10+4*c.c11-4*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def B10 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9+8*c.c10
def X11 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9-3*c.c10-12*c.c11-4*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def B11 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9-3*c.c10+11*c.c11
def X12 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9-3*c.c10+2*c.c11-18*c.c12-3*c.c13+3*c.c14-3*c.c15+30*c.c16
def B12 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9-3*c.c10+2*c.c11+9*c.c12
def X13 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9-3*c.c10+2*c.c11-3*c.c12-18*c.c13+3*c.c14-3*c.c15+30*c.c16
def B13 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9-3*c.c10+2*c.c11-3*c.c12+12*c.c13
def X14 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9-3*c.c10+2*c.c11-3*c.c12-2*c.c13-13*c.c14-3*c.c15+30*c.c16
def B14 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9-3*c.c10+2*c.c11-3*c.c12-2*c.c13+14*c.c14
def X15 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9-3*c.c10+2*c.c11-3*c.c12-2*c.c13+c.c14-17*c.c15+30*c.c16
def B15 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9-3*c.c10+2*c.c11-3*c.c12-2*c.c13+c.c14+13*c.c15
def X16 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9-3*c.c10+2*c.c11-3*c.c12-2*c.c13+c.c14-2*c.c15+15*c.c16
def B16 (c : Cuts) (H : Int) := H-c.c1+4*c.c2-7*c.c3+2*c.c4-4*c.c5+3*c.c6-6*c.c7-2*c.c8+4*c.c9-3*c.c10+2*c.c11-3*c.c12-2*c.c13+c.c14-2*c.c15+15*c.c16

variable {c : Cuts}

theorem choose (r : Int) : ∃ c : Cuts, ∃ H a : Int, Near r c ∧ 1≤H ∧ H≤16 ∧ 16*a=11*(3*r-1)+1-3*H-2*D c := by
  let c:=nearest r
  let H:=1+((11*(11*(3*r-1)+1-2*D c-3*1))%16)
  refine ⟨c,H,(11*(3*r-1)+1-3*H-2*D c)/16,?_,?_,?_,?_⟩
  · unfold Near c nearest;dsimp only;omega
  all_goals unfold H;omega

theorem checks (hr : 4600≤r) (z : Near r c) (h : 1≤H) (u : H≤16)
    (a : 16*n=11*(3*r-1)+1-3*H-2*D c) :
    0≤n ∧ 11*(3*r-1)+1-H-(D c+H)≤(2*r-H)*17 ∧
    1-11+(2*17+1-3*11)*n-2*gain c<0 := by
  unfold Near at z;unfold D at a ⊢;unfold gain;omega

end E612.Lane.OddArm
