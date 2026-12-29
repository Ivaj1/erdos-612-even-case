import JettySide
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

structure Halved (r q A B C D P T u v : Int) : Prop where
  px : 1≤P
  pt : 1≤T
  middle : sector r P T
  ordered : B≤A → D≤C → T≤P
  costs : u+v=q+9
  small : 63≤u ∧ 63≤v ∧ u<q ∧ v<q
  left1 : 8≤B+u-T ∨ B+q-D+8≤2*(B+u-T)
  left2 : 8≤T+v-D ∨ B+q-D+8≤2*(T+v-D)
  right1 : 8≤P+u-A ∨ C+q-A+8≤2*(P+u-A)
  right2 : 8≤C+v-P ∨ C+q-A+8≤2*(C+v-P)
  aSide : 8≤T+v-D ∨ P≤A ∨ B+q-D+9≤2*(T+v-D) ∧ 4*P≤2*A+27*r-10
  bSide : 8≤P+u-A ∨ T≤D ∨ C+q-A+9≤2*(P+u-A) ∧ 4*T≤2*D+27*r-10

theorem divide (s : pivot r q A B C D) (e : 118≤q) :
    ∃ P T u v, Halved r q A B C D P T u v := by
  have hx:=s.hx;have hz:=s.hz;have hL:=s.hL;have hR:=s.hR
  have h:=s.start;have g:=s.finish
  unfold sector at h g
  by_cases big : A<C
  · let u:=(B+q-D+9)/2+(B+D)/2-B
    refine ⟨(A+C)/2,(B+D)/2,u,q+9-u,?_⟩
    unfold u
    constructor <;> try unfold sector
    all_goals omega
  by_cases small : D<B
  · let v:=(C+q-A+9)/2+(A+C)/2-C
    refine ⟨(A+C)/2,(B+D)/2,q+9-v,v,?_⟩
    unfold v
    constructor <;> try unfold sector
    all_goals omega
  by_cases c : q%2=0 ∧ (A+C)%2=1 ∧ (B+D)%2=1
  · refine ⟨(A+C+1)/2,(B+D)/2,(q+9)/2,(q+10)/2,?_⟩
    constructor <;> try unfold sector
    all_goals omega
  by_cases b : q%2=0 ∧ (A+C)%2=1
  · refine ⟨(A+C)/2,(B+D)/2,(q+10)/2,(q+9)/2,?_⟩
    constructor <;> try unfold sector
    all_goals omega
  refine ⟨(A+C)/2,(B+D)/2,(q+9)/2,(q+10)/2,?_⟩
  constructor <;> try unfold sector
  all_goals omega
end E612.Jetty
