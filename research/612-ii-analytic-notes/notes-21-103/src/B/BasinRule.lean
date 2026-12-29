import BasinMargin
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


def leftValue (r : Int) := 40040*(27*r-9)-34320*max 0 (3*r-11)
def offset (r G : Int) := max 63 (10+max ((G-leftValue r)/440440)
    ((G-leftValue r-5005*(37*r+7))/280280))
def idx (r t : Int) := 4*((t+3*r-3)/26)-3*r+3+min 3 ((t+3*r-3)%26)
def push (r t : Int) := tile r (idx r t) t
def gross (r X Y k : Int) := pool r X Y+40040*37*(k+3)
def pivot (r X Y k : Int) := 27*r-offset r (gross r X Y k)-25*(k+3)+1
def test (r X Y k : Int) : Prop :=
    gross r X Y k<20020*75*r ∧ 2*X+Y<pivot r X Y k ∧
       25*pool r X Y<push r (pivot r X Y k)

theorem pointed (r t : Int) : threshold r (idx r t)<t := by
  unfold threshold idx;omega

theorem maximal (h : threshold r k<t) : k≤idx r t := by
  unfold threshold at h;unfold idx;omega

theorem enough (r G : Int) : 63≤offset r G ∧ G<edgeCost r (offset r G) := by
  unfold offset edgeCost leftValue;omega

theorem smallest (i : 63≤d) (h : u<edgeCost r d) : offset r u≤d := by
  unfold offset leftValue;unfold edgeCost at h;omega

theorem filter (hr : 80≤r) (g : 1≤B) (st : sector r A B)
    (t : Below r A B X Y h N h) (e : test r X Y k) :
    Reef.tag r A B<2*(h-k) := by
  by_cases j : 2*(h-k)≤Reef.tag r A B
  · have c:=enough r (gross r X Y k)
    obtain ⟨i,a,b⟩:=e
    have d : 2*A+B-25*h≤27*r-offset r (gross r X Y k)-25*(k+3) := by
      by_cases m : pivot r X Y k≤2*A+B-25*h
      · have w:=pointed r (pivot r X Y k)
        rcases refined t (k:=idx r (pivot r X Y k)) (by omega) with z|z
        · omega
        have :=jump (r:=r) (k:=idx r (pivot r X Y k)) m
        unfold push at b;omega
      unfold pivot at m;omega
    obtain ⟨l,u⟩:=member hr g st j c.1 d
    have :=flow (forget t)
    unfold minimum at l
    unfold gross at *
    omega
  omega

def effective (k δ η m : Int) := k+(min δ (max (-m) (-2*m-η)))/2
theorem enoughShare (hr : 80≤r) (g : 1≤B) (st : sector r A B)
    (t : Below r A B X Y h N h) (e : test r X Y (effective k u v m)) :
    Bank.share u v m (2*(h-k)-Reef.tag r A B) := by
  have :=filter hr g st t e
  unfold effective at this;unfold Bank.share;omega

theorem passes : test 80 465 112 (effective 15 5 17 (-1)) := by
  unfold test;decide +kernel

theorem prices80 (r : Int) (h : r=80) :
   pool r 465 112=40040*2215+30030 ∧ pivot r 465 112 15=1617 ∧
   offset r (gross r 465 112 15)=94 ∧ idx r 1617=50 := by subst r;decide +kernel
end E612.Basin
