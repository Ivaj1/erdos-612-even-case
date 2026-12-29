import BasinSector
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



def balance (r X Y k h : Int) := pool r X Y+40040*37*(k+3-h)
def edgeAt (r X Y k h : Int) := 27*r-offset r (balance r X Y k h)-25*(k+3)+1
def excludes (r X Y k h : Int) : Prop :=
    balance r X Y k h<20020*75*r ∧ 2*X+Y-25*h<edgeAt r X Y k h ∧
       25*(pool r X Y-40040*37*h)<push r (edgeAt r X Y k h)

theorem across (t : Below r A B X Y M N h) (cut : threshold r k<2*A+B-25*h) :
    (2*A+B-25*h≤2*X+Y-25*(h-M) ∧ N=0) ∨
    tile r k (2*A+B-25*h)≤25*(pool r X Y-40040*37*(h-M)) := by
  induction t with
  | stop a b => left;omega
  | @move L x y z R p q w C D M N h a b s t ih =>
    by_cases v : p+q+w≤27
    · have l:=tiled s a v (k:=k) (by omega)
      have g:=jump (r:=r) (k:=k) (by omega : 2*x+L-25*h≤2*x+L)
      have :=flow (forget t)
      right;omega
    have d:2*x+L-25*h≤2*R+z-25*(h-(p+q+w-27)) := by
      have :=s.hw;have :=s.left;have :=s.right;omega
    rcases ih (by omega) with c|c
    · left;omega
    have :=jump (r:=r) (k:=k) d
    right;omega


theorem interval (hr : 80≤r) (g : 1≤B) (st : sector r A B)
    (t : Below r A B X Y M N h) (e : excludes r X Y k (h-M)) :
    Reef.tag r A B<2*(h-k) := by
  by_cases j : 2*(h-k)≤Reef.tag r A B
  · have c:=enough r (balance r X Y k (h-M))
    obtain ⟨i,a,b⟩:=e
    have d : 2*A+B-25*h≤27*r-offset r (balance r X Y k (h-M))-25*(k+3) := by
      by_cases m : edgeAt r X Y k (h-M)≤2*A+B-25*h
      · have w:=pointed r (edgeAt r X Y k (h-M))
        rcases across t (k:=idx r (edgeAt r X Y k (h-M))) (by omega) with z|z
        · omega
        have :=jump (r:=r) (k:=idx r (edgeAt r X Y k (h-M))) m
        unfold push at b;omega
      unfold edgeAt at m;omega
    obtain ⟨l,u⟩:=member hr g st j c.1 d
    have :=flow (forget t)
    unfold minimum at l
    unfold balance at *
    omega
  omega

theorem intervalShare (hr : 80≤r) (g : 1≤B) (st : sector r A B)
    (t : Below r A B X Y M N h) (e : excludes r X Y (effective k u v m) (h-M)) :
    Bank.share u v m (2*(h-k)-Reef.tag r A B) := by
  have :=interval hr g st t e
  unfold effective at this;unfold Bank.share;omega

theorem side (hr : 80≤r) (g : 1≤B) (st : sector r A B)
    (t : Below r A B X Y M N h) (j : 2*(h-k)≤Reef.tag r A B)
    (a : 50*(k+3)≤11*r) (d : 2*X+Y-25*(h-M)≤20*r) :
    10010*111*r+40040*37*(h-M)<pool r X Y := by
  by_cases z : pool r X Y≤10010*111*r+40040*37*(h-M)
  · have b : 100*balance r X Y k (h-M)≤40040*3589*r := by unfold balance;omega
    have f : 250*(offset r (balance r X Y k (h-M))-10)≤261*r := by
      unfold offset leftValue;omega
    have l : 2557*r≤125*(edgeAt r X Y k (h-M)+9) := by unfold edgeAt;omega
    have :=reachTotal hr l
    have e : excludes r X Y k (h-M) := by unfold excludes;omega
    have :=interval hr g st t e;omega
  omega
end E612.Basin
