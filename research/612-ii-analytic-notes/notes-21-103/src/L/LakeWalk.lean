import LakeBill
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

inductive Below (r : Int) : Int → Int → Int → Int → Int → Int → Int → Prop where
| stop {A B h : Int} (a : B≤A) (b : 0≤h) : Below r A B A B 0 0 h
| move {L x y z R p q w C D M N h : Int} (a : L≤x) (b : 0≤h)
    (s : Window r L x y z R p q w)
    (t : Below r R z C D M N (h-(p+q+w-27))) :
    Below r x L C D (p+q+w-27+M) (max 0 (27-p-q-w)+N) h

theorem shiftRoad (t : Below r A B C D M N h) (e : h=k) (f : M=I) (g : N=J) :
    Below r A B C D I J k := by rwa [←e,←f,←g]

theorem forget (t : Below r A B C D M N h) : Road r upper A B C D M N := by
  induction t with
  | stop a b => exact .stop a
  | move a b s t ih => exact .move a s ih

theorem roof (t : Below r A B C D M N h) : 0≤h ∧ M≤h := by
  induction t with
  | stop => omega
  | move => omega

def credit (r A B h : Int) := 12*(A+10*B)-pay r A h

theorem book (s : Step r L x y z R p q w) (a : L≤x)
    (u : 0≤h) (v : p+q+w-27≤h) :
    R+(h-(p+q+w-27))+2≤x+h ∧
    credit r x L h+12*(R-x+10*(z-L)+rate r x*(p+q+w-27))≤
      credit r R z (h-(p+q+w-27)) := by
  have := s.right;have := horizontal s a
  have := transfer (R:=R) (x:=x) s.hr u v (by omega)
  unfold credit;omega

theorem walk (t : Below r A B C D M N h) :
    C+(h-M)≤A+h ∧ credit r A B h≤credit r C D (h-M) := by
  induction t with
  | stop a b => simp
  | @move L x y z R p q w C D M N h a b s t ih =>
    have := book s.toStep a b (by have := (roof t).1;omega)
    have := localCost s.toStep a
    rw [show h-(p+q+w-27+M)=h-(p+q+w-27)-M by omega]
    omega

theorem prepaid (t : Below r A B C D h N h) :
    C≤A+h ∧ 12*(A+10*B)-pay r A h≤12*(C+10*D) := by
  have e := walk t
  unfold credit at e
  rw [Int.sub_self,zero] at e
  omega

theorem drop (t : Below r A B C D M N 0) :
    C-M≤A ∧ 12*(A+10*B)+pay r C (-M)≤12*(C+10*D) ∧ A-C-10*M≤10*(D-B) := by
  have e := walk t
  unfold credit at e
  rw [Int.zero_sub,zero] at e
  have := charge (r:=r) (x:=C) (h:= -M) (by have := roof t;omega)
  omega
end E612.Lake
