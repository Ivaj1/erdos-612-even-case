import ReedCycle
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

def build (t a b c e h g j k P Q T n : Int) : Prop :=
  let B:=2*t+n
  let u:=(B+1)/2
  let A:=8*t+h+g+j+k-e-P-Q-T-B
  let X:=A+P-h
  let Y:=X+Q-g
  let U:=Y+T-j
  let p:=max ((A+1)/2) ((8*t+3*a-4*A+4)/5)
  let v:=max ((8*t-e-B+u+3)/4) ((2*B+u-e+2)/3)
  let z:=e+v-u
  Plan t a b c e h g j k P Q T A B X Y U p (p+A-a) u v z (v+z-B)
theorem obtainWord {T : Int} (r : build t a b c e h g j k P Q T n) : Counter 3 t := by
  unfold build at r
  exact cycle r

def tail (t n : Int) : Prop :=
  (32≤t ∧ t≤36 ∧ n=3) ∨ (37≤t ∧ n=4)

def cut (t : Int) : Int := if t≤30 then 2 else if t≤36 then 3 else 4

theorem beyond (ht : 32≤t) : tail t (cut t) := by
  unfold tail cut;split <;>first|omega|split <;>omega

end E612.Reed
