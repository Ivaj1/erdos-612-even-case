import BasinInterval
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



theorem highStart (hr : 80≤r) (g : 1≤B) (st : sector r A B)
    (j : 2*(h-k)≤Reef.tag r A B) (o : 0≤h) (i : B≤A) (a : 50*(k+3)≤11*r) :
    4*r≤A := by
  by_cases q : k≤h
  · by_cases d : A+B≤13*r
    · have :=deep hr g d;omega
    omega
  have :=remote hr g st (by omega : 0≤k-h) (by omega)
  omega

theorem reach4 (t : Below r A B X Y h N h) (e : 4*r≤A) (i : X<4*r) :
    ∃ U V M J I, Below r A B U V M J h ∧ Below r U V X Y (h-M) I (h-M) ∧
        4*r≤U ∧ U<4*r+24+(h-M) := by
  suffices v : ∀ {A B X Y M N h}, Below r A B X Y M N h → M=h → 4*r≤A → X<4*r →
    ∃ U V b J I, Below r A B U V b J h ∧ Below r U V X Y (h-b) I (h-b) ∧
        4*r≤U ∧ U<4*r+24+(h-b) by
    exact v t rfl e i
  intro A B X Y M N h path
  induction path with
  | stop => intros;omega
  | @move L x y z R p q w C D M N h a b s t ih =>
    intro he u v
    by_cases k : R<4*r
    · have :=s.right;have :=s.hp;have :=s.hw;have :=(roof t).1
      refine ⟨x,L,0,0,max 0 (27-p-q-w)+N,.stop a b,?_,u,by omega⟩
      exact shiftRoad (Below.move a b s t) (by omega) (by omega) rfl
    obtain ⟨U,V,P,J,I,d,f,m,n⟩ := ih (by omega) (by omega) v
    refine ⟨U,V,_,_,I,Below.move a b s d,?_,m,by omega⟩
    exact shiftRoad f (by omega) (by omega) rfl

theorem feeBound (hr : 80≤r) (e : 4*r≤U) (o : 0≤h) :
    pay r U h≤264*h+228*max 0 (U+h-7*r-r/2) := by
  have f : ∀ b, fee b U h≤12*h := by intro b;unfold fee;omega
  have q : fee (90*r) U h≤12*max 0 (U+h-7*r-r/2) := by unfold fee;omega
  have :=f (12*r);have :=f (20*r);have :=f (27*r)
  have :=f (40*r);have :=f (66*r)
  unfold pay;omega

theorem lowSide (hr : 80≤r) (g : 1≤B) (st : sector r A B)
    (t : Below r A B X Y h N h) (j : 2*(h-k)≤Reef.tag r A B)
    (a : 50*(k+3)≤11*r) (d : X<4*r) :
    67*r<52*Y := by
  have hd:= highStart hr g st j (roof t).1 (Bank.ends (forget t)).1 a
  obtain ⟨U,V,M,J,I,u,v,e,b⟩:=reach4 t hd d
  have f : V≤U :=(Bank.ends (forget u)).2.1
  have z:= (roof v).1
  have l:=side hr g st u j a (by omega)
  have p :=prepaid v
  have w:=feeBound hr e z
  have : 0≤mask r U V ∧ 0≤paid r U V := by unfold mask paid;omega
  unfold pool line13 ceilPrice at l
  omega
end E612.Basin
