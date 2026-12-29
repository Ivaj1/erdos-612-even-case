import CoralTurn
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

theorem eqRegion (f : region r x L h n) (i : X=x) (j : Y=L) (d : a=h) (e : b=n) :
    region r X Y a b := by rwa [i,j,d,e]

theorem splitMix (s : Mix r x L h n g) : scheme r x L h n g := by
  induction s with
  | stop ok lo hi => exact .inl ⟨rfl,⟨ok,lo,by omega⟩⟩
  | @H x L h n g v t ih =>
    rcases ih with ⟨rfl,u⟩|⟨a,b,c,p,u⟩
    · have f:=Span.move v (.inr rfl) ((span_iff v.1.hr).2 u)
      exact .inl ⟨rfl,by simpa using required f⟩
    obtain ⟨_,_,_,ha,hb,hc,cg,l1,l2,l3,l4⟩:=p
    obtain ⟨o,w,_,ge,_⟩:=limits v (.inr rfl)
    refine .inr ⟨a+1,b,c,⟨o,w,ge,by omega,hb,hc,cg,by omega,by omega,
      fun d => by have :=l3 d;omega,?_⟩,?_⟩
    · intro d; apply gateMove (l4 d) <;> omega
    apply eqRegion u <;> omega
  | @N x L h n g v t ih =>
    rcases ih with ⟨rfl,u⟩|⟨a,b,c,p,u⟩
    · have f:=Span.move v (.inl rfl) ((span_iff v.1.hr).2 u)
      exact .inl ⟨rfl,by simpa using required f⟩
    obtain ⟨_,_,_,ha,hb,hc,cg,l1,l2,_,_⟩:=p
    obtain ⟨o,w,_,ge,_⟩:=limits v (.inl rfl)
    refine .inr ⟨a,b+1,0,⟨o,w,gateEarly ge v.1.hr w,ha,by omega,by omega,by omega,by omega,by omega,
      by omega,?_⟩,?_⟩
    · intro d;apply gateMove ge <;> omega
    apply eqRegion u <;> omega
  | @G x L h n g v t ih =>
    have ge:=turnEarly (turnNeeds v)
    obtain ⟨o,w,ll,rr⟩:=turnNeeds v
    rcases ih with ⟨rfl,u⟩|⟨a,b,c,p,u⟩
    · refine .inr ⟨0,0,0,⟨o,w,ge,by omega⟩,?_⟩
      apply eqRegion u <;> omega
    obtain ⟨_,_,_,ha,hb,hc,cg,l1,l2,l3,l4⟩:=p
    refine .inr ⟨a,b,c+1,⟨o,w,ge,ha,hb,by omega,by omega,by omega,by omega,?_,?_⟩,?_⟩
    · intro d;by_cases z : 0<c
      · have :=l3 z;omega
      omega
    · intro d;apply gateMove (l4 d) <;> omega
    apply eqRegion u <;> omega
end E612.Coral
