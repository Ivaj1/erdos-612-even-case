import YewBase
namespace E612.Yew
open E612.Large
set_option maxHeartbeats 8500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q R S T a b c d A X Y U V W B p q u v z w : Int}

variable {h j l : Int}
set_option maxHeartbeats 24000000
theorem guard (ht : 32≤t) (wt : 12*l+32≤t) (wl : t≤12*l+43)
    (ro : 2*t-l=B)
    (hh : (h=1 ∧ j=1 ∧ 7*A=19*t+7*l+23) ∨
          (h=2 ∧ j=2 ∧ (7*A=19*t+7*l+21 ∨ 7*A=19*t+7*l+25 ∨
              7*A=19*t+7*l+26 ∨ 7*A=19*t+7*l+29)) ∨
          (h=2 ∧ j=1 ∧ (7*A=19*t+7*l+20 ∨ 7*A=19*t+7*l+24))) :
    quota t A h B j := by
  have ar : 7*A≥19*t+7*l+20 ∧ h≥1 ∧ j≥1:=by omega
  unfold quota
  by_cases long : 100≤t
  · clear hh
    omega
  grind -ring (liaSteps := 60000)

end E612.Yew
