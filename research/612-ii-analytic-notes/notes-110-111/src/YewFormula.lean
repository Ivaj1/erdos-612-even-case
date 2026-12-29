import YewLong
namespace E612.Yew
open E612.Large
set_option maxHeartbeats 8500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q R S T a b c d A X Y U V W B p q u v z w : Int}

variable {h f g i j : Int}
def price (t i a b : Int) := (11*t-a-i*(b-a)-min 0 (b-a)+6)/7

def formula (t h f g i j : Int) : Prop :=
  let P:=price t 2 h f
  let Q:=price t 3 f g
  let R:=price t 4 g i
  let S:=price t 5 i j
  let B:=2*t-(t-32)/12
  let A:=11*t+5-j-P-Q-R-S-B
  let X:=A+P-1
  let Y:=X+Q-1
  let U:=Y+R-1
  let V:=U+S-1
  let a:=(6*A+7*(A/2)+7*h-11*t)/24
  let b:=(11*t+10*a-6*A+6)/7
  let u:=(B+1)/2
  let v:=max ((11*t+u-B-j+5)/6) ((2*B+u-j+2)/3)
  let z:=j+v-u
  Long t h f g i j P Q R S A B X Y U V a b u v z (v+z-B)

theorem chosen (s : formula t h f g i j) : Counter 4 t := by
  unfold formula at s;exact chain s
end E612.Yew
