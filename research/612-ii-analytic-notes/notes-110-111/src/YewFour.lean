import YewGuard
namespace E612.Yew
open E612.Large
set_option maxHeartbeats 25000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q R S T a b c d A X Y U V W B p q u v z w : Int}

theorem bump (ht : 32≤t) (h : 11*t%7=4) :
    formula t 1 1 2 1 1 := by
  unfold formula
  extract_lets P Q R S B A X Y U V a b u v z
  have e:=side (A:=A) (h:=1) (t:=t) (a:=a) (b:=b) rfl rfl
  have eq : quota t A 1 B 1:=by
    apply guard (l:=(t-32)/12) ht (by omega) (by omega) rfl
    unfold A P Q R S price B
    clear e
    simp +arith [Int.min_def]
    rcases (show 11*t%7=0 ∨ 11*t%7=1 ∨ 11*t%7=2 ∨ 11*t%7=3 ∨ 11*t%7=4 ∨ 11*t%7=5 ∨ 11*t%7=6 by omega) with m|m|m|m|m|m|m <;> omega
  obtain ⟨ok,bal⟩:=quotaLaw (a:=a) (b:=b) (u:=u) (v:=v) rfl rfl rfl rfl eq
  constructor
  all_goals try exact bal
  all_goals try apply Span.mk
  all_goals try unfold usable
  all_goals try simp +arith only [X,Y,U,V,A,P,Q,R,S,price,B,a,b,u,v,z] at *
  all_goals try omega
  all_goals grind -ring

end E612.Yew
