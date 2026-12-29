import YewFormula
namespace E612.Yew
open E612.Large
set_option maxHeartbeats 8500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q R S T a b c d A X Y U V W B p q u v z w : Int}

variable {h f g i j : Int}
theorem side (a0 : a=(6*A+7*(A/2)+7*h-11*t)/24) (b0 : b=(11*t+10*a-6*A+6)/7) :
    A≤2*(A+h-b-2*a) := by
  have c : 11*t+10*a-6*A+6<((A/2+h-2*a)+1)*7:=by omega
  have z:=(Int.ediv_lt_iff_lt_mul (show (0:Int)<7 by decide)).mpr c;omega

def quota (t A h B j : Int) : Prop :=
  let a:=(6*A+7*(A/2)+7*h-11*t)/24
  let b:=(11*t+10*a-6*A+6)/7
  let u:=(B+1)/2
  let v:=max ((11*t+u-B-j+5)/6) ((2*B+u-j+2)/3)
  11*t+10*b≤19*a ∧ t+10-2*B+2*v-a<0

theorem quotaLaw (av : a=(6*A+7*(A/2)+7*h-11*t)/24)
    (bv : b=(11*t+10*a-6*A+6)/7)
    (uv : u=(B+1)/2) (vv : v=max ((11*t+u-B-j+5)/6) ((2*B+u-j+2)/3))
    (hy : quota t A h B j) : 11*t+10*b≤19*a ∧ t+10-2*B+2*v-a<0 := by
  unfold quota at hy
  rw [vv,uv,bv,av];exact hy

end E612.Yew
