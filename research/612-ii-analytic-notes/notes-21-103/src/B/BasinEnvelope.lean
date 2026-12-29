import BasinFirst
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


def bound (r t : Int) := min (36960*(25*front r t-13*t)) (5720*(12000-300*r))
def wall (r t : Int) := bound r t + 40040*37*t

theorem mono (h : u≤v) : bound r u≤bound r v := by
  unfold bound front;omega
theorem slopeMin (h : u≤v) : wall r u+40040*37*(v-u)≤wall r v := by
  have := mono (r:=r) h;unfold wall;omega

theorem floor13 (hr : 16≤r) :
    40040*(2*x+13*L)-68640*paid r x L≤fund r x L := by
  have z : 880*x≤ceilPrice r x+440*87*r := by
    unfold ceilPrice;omega
  unfold fund base line13;omega

theorem openFace (s : Window r L x y z R p q w) (g : p+q+w≤27) :
    wall r (2*x+L)≤25*fund r x L := by
  have z := floor13 (x:=x) (L:=L) s.hr
  have e:=face s.toStep g
  unfold wall bound
  by_cases f : 12*r+1<x+L
  · have :=cap s g f;omega
  have : paid r x L=0 := by unfold paid;omega
  omega

theorem firstTurn (t : Below r A B X Y M N h) :
    (2*A+B-25*h≤2*X+Y ∧ N=0) ∨
    wall r (2*A+B-25*h)≤25*(fund r X Y-40040*37*(h-M)) := by
  induction t with
  | stop a b => left;omega
  | @move L x y z R p q w C D M N h a b s t ih =>
    by_cases v : p+q+w≤27
    · have l:=openFace s v
      have g:=slopeMin (r:=r) (by omega : 2*x+L-25*h≤2*x+L)
      have :=one s.toStep a;have :=path (forget t)
      right;omega
    have d:2*x+L-25*h≤2*R+z-25*(h-(p+q+w-27)) := by
      have :=s.hw;have :=s.left;have :=s.right;omega
    rcases ih with c|c
    · left;omega
    have :=slopeMin (r:=r) d
    right;omega

theorem joined (t : Below r A B X Y h N h)
    (s : Window r Y X y z R p q w) (g : p+q+w≤27) :
    wall r (2*A+B-25*h)≤25*fund r X Y := by
  rcases firstTurn t with v|v
  · have :=slopeMin (r:=r) v.1;have :=openFace s g;omega
  omega

theorem exact80 (t : Below 80 A B 465 112 h N h) : 2*A+B-25*h≤1688 := by
  have w : wall 80 1689>25*fund 80 465 112 := by decide +kernel
  rcases firstTurn t with v|v
  · omega
  by_cases e : 1689≤2*A+B-25*h
  · have :=slopeMin (r:=80) e;omega
  omega
end E612.Basin
