import DoveRise
namespace E612.Dove
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {A B D L x y z R p q w r d k s j I b m : Int}
variable {P Q W X Y Z H G J T S U V F C a e f g h l t v u : Rat}

def err (p q w : Int) := max 0 (max (p*(9-p)) (p*(9-q)-(q-p)*(q-w)))

theorem faces (hr : 360≤r) (first : q*x+p*y≤2*r*p*q)
    (tr : x+y+z=27*r-9+q) (left : L=z+p-q) (right : R=x+w-q) :
    360*((q-p)*x-p*L)≤r*(360*p*(2*q-27)+err p q w) ∧
    360*((q-p)*R-p*z)≤r*(360*p*(2*q-27)+err p q w) := by
  have h : 0≤err p q w ∧ p*(9-p)≤err p q w ∧ p*(9-q)-(q-p)*(q-w)≤err p q w := by
    unfold err;omega
  have :=Int.mul_le_mul_of_nonneg_right hr h.1
  have :=congrArg (fun t=>p*t) tr
  have :=congrArg (fun t=>p*t) left
  have :=congrArg (fun t=>q*t) right
  have :=congrArg (fun t=>p*t) right
  grind

theorem shadow (hi : 11*V≤37*X-54) (a : 127/20<X) (b : W≤V)
    (c : H≤W+6*(54/360)) (u : X≤Y+54/360) :
    127/20-54/360≤Y ∧ 11*H≤37*Y-54+103*(54/360) := by grind

variable {A' B' s' v' m' : Rat}
theorem neutralOnly (hr : 360≤r) (sg : B≤A) (i : 0≤I) (h : j≤7) (lo : 0≤m)
    (tag : 2≤j → 3*r-1≤A-B) (bound : A-B≤60*I+60+2*m)
    (neutral : I=0 → m=0 → A+B≤13*r)
    (old : 14*r-58+j≤A+B ∨ 27*r-64+j≤2*A+B ∨ 27*r-103+2*j≤A+2*B) :
    j≤2*I+m := by
  omega

end E612.Dove
