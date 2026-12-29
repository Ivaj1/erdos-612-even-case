import LaneJoin
namespace E612.Lane.SecondArm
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
  c17 : Int
  c18 : Int
  c19 : Int
  c20 : Int

def D (c : Cuts) := 2*c.c1-4*c.c2+3*c.c3+4*c.c4+c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def gain (c : Cuts) := -c.c1-c.c2+c.c4+c.c5-2*c.c6-c.c7-c.c9-c.c11+c.c13-c.c14+c.c15-c.c16+3*c.c20

def Near (r : Int) (c : Cuts) : Prop :=
  -50000≤100000*c.c1-668*r ∧ 100000*c.c1-668*r≤50000 ∧
  -50000≤100000*c.c2-28363*r ∧ 100000*c.c2-28363*r≤50000 ∧
  -50000≤100000*c.c3-32482*r ∧ 100000*c.c3-32482*r≤50000 ∧
  -50000≤100000*c.c4-38024*r ∧ 100000*c.c4-38024*r≤50000 ∧
  -50000≤100000*c.c5-44215*r ∧ 100000*c.c5-44215*r≤50000 ∧
  -50000≤100000*c.c6-51104*r ∧ 100000*c.c6-51104*r≤50000 ∧
  -50000≤100000*c.c7-56493*r ∧ 100000*c.c7-56493*r≤50000 ∧
  -50000≤100000*c.c8-57917*r ∧ 100000*c.c8-57917*r≤50000 ∧
  -50000≤100000*c.c9-62820*r ∧ 100000*c.c9-62820*r≤50000 ∧
  -50000≤100000*c.c10-65584*r ∧ 100000*c.c10-65584*r≤50000 ∧
  -50000≤100000*c.c11-66161*r ∧ 100000*c.c11-66161*r≤50000 ∧
  -50000≤100000*c.c12-67049*r ∧ 100000*c.c12-67049*r≤50000 ∧
  -50000≤100000*c.c13-67379*r ∧ 100000*c.c13-67379*r≤50000 ∧
  -50000≤100000*c.c14-70941*r ∧ 100000*c.c14-70941*r≤50000 ∧
  -50000≤100000*c.c15-72922*r ∧ 100000*c.c15-72922*r≤50000 ∧
  -50000≤100000*c.c16-75462*r ∧ 100000*c.c16-75462*r≤50000 ∧
  -50000≤100000*c.c17-78050*r ∧ 100000*c.c17-78050*r≤50000 ∧
  -50000≤100000*c.c18-79441*r ∧ 100000*c.c18-79441*r≤50000 ∧
  -50000≤100000*c.c19-82240*r ∧ 100000*c.c19-82240*r≤50000 ∧
  -50000≤100000*c.c20-82846*r ∧ 100000*c.c20-82846*r≤50000

def nearest (r : Int) : Cuts :=
  ⟨(668*r+50000)/100000,
   (28363*r+50000)/100000,
   (32482*r+50000)/100000,
   (38024*r+50000)/100000,
   (44215*r+50000)/100000,
   (51104*r+50000)/100000,
   (56493*r+50000)/100000,
   (57917*r+50000)/100000,
   (62820*r+50000)/100000,
   (65584*r+50000)/100000,
   (66161*r+50000)/100000,
   (67049*r+50000)/100000,
   (67379*r+50000)/100000,
   (70941*r+50000)/100000,
   (72922*r+50000)/100000,
   (75462*r+50000)/100000,
   (78050*r+50000)/100000,
   (79441*r+50000)/100000,
   (82240*r+50000)/100000,
   (82846*r+50000)/100000⟩

def X0 (c : Cuts) (H : Int) := H+2*c.c1-4*c.c2+3*c.c3+4*c.c4+c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B0 (_c : Cuts) (H : Int) := H
def X1 (c : Cuts) (H : Int) := H-15*c.c1-4*c.c2+3*c.c3+4*c.c4+c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B1 (c : Cuts) (H : Int) := H+2*c.c1
def X2 (c : Cuts) (H : Int) := H+c.c1-20*c.c2+3*c.c3+4*c.c4+c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B2 (c : Cuts) (H : Int) := H+c.c1+c.c2
def X3 (c : Cuts) (H : Int) := H+c.c1-3*c.c2-14*c.c3+4*c.c4+c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B3 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+4*c.c3
def X4 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3-12*c.c4+c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B4 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+2*c.c4
def X5 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4-14*c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B5 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4-c.c5
def X6 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-20*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B6 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-2*c.c6
def X7 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-20*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B7 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6+2*c.c7
def X8 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-17*c.c8-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B8 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7+5*c.c8
def X9 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-17*c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B9 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8+6*c.c9
def X10 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-19*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B10 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9+7*c.c10
def X11 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-18*c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B11 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10+9*c.c11
def X12 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-20*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B12 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11+10*c.c12
def X13 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12-11*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B13 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+12*c.c13
def X14 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-19*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B14 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13+8*c.c14
def X15 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14-12*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B15 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+11*c.c15
def X16 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-18*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B16 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15+9*c.c16
def X17 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-18*c.c17+3*c.c18-3*c.c19+30*c.c20
def B17 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16+12*c.c17
def X18 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-2*c.c17-13*c.c18-3*c.c19+30*c.c20
def B18 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-2*c.c17+14*c.c18
def X19 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-2*c.c17+c.c18-17*c.c19+30*c.c20
def B19 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-2*c.c17+c.c18+13*c.c19
def X20 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-2*c.c17+c.c18-2*c.c19+15*c.c20
def B20 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-2*c.c17+c.c18-2*c.c19+15*c.c20

variable {c : Cuts}

theorem choose (r : Int) : ∃ c : Cuts, ∃ H a : Int, Near r c ∧ 1≤H ∧ H≤16 ∧ 16*a=11*(3*r-1)+1-3*H-2*D c := by
  let c:=nearest r
  let H:=1+((11*(11*(3*r-1)+1-2*D c-3*1))%16)
  refine ⟨c,H,(11*(3*r-1)+1-3*H-2*D c)/16,?_,?_,?_,?_⟩
  · unfold Near c nearest;dsimp only;omega
  all_goals unfold H;omega

theorem checks (hr : 1000≤r) (z : Near r c) (h : 1≤H) (u : H≤16)
    (a : 16*n=11*(3*r-1)+1-3*H-2*D c) :
    0≤n ∧ 11*(3*r-1)+1-H-(D c+H)≤(2*r-H)*17 ∧
    1-11+(2*17+1-3*11)*n-2*gain c<0 := by
  unfold Near at z;unfold D at a ⊢;unfold gain;omega

end E612.Lane.SecondArm
