import GladeArc
namespace E612.Glade
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {A B D L x y z R p q w r d k s j I b m : Int}
variable {P Q W X Y Z H G J T S U V F C a e f g h l t v u : Rat}

def err (p q w : Int) := max 0 (max (p*(9-p)) (p*(9-q)-(q-p)*(q-w)))

theorem faces (hr : 390≤r) (first : q*x+p*y≤2*r*p*q)
    (tr : x+y+z=27*r-9+q) (left : L=z+p-q) (right : R=x+w-q) :
    390*((q-p)*x-p*L)≤r*(390*p*(2*q-27)+err p q w) ∧
    390*((q-p)*R-p*z)≤r*(390*p*(2*q-27)+err p q w) := by
  have h : 0≤err p q w ∧ p*(9-p)≤err p q w ∧ p*(9-q)-(q-p)*(q-w)≤err p q w := by
    unfold err;omega
  have :=Int.mul_le_mul_of_nonneg_right hr h.1
  have :=congrArg (fun t=>p*t) tr
  have :=congrArg (fun t=>p*t) left
  have :=congrArg (fun t=>q*t) right
  have :=congrArg (fun t=>p*t) right
  grind

theorem early (hr : 390≤r) (a : j≤7)
    (s : 1809*r-3886-400*(7-j)≤k+1675*I)
    (m0 : k≤67*(2*x+L+max 0 (L-r))) (x0 : x≤12*r) (x1 : x+L≤13*r) :
    4*r≤37*(2*I-j) := by omega

theorem loss (h : L≤x) (g : 3*(x+L)≤25*r) :
    2*(2*x+13*L+5*(x-L))≤125*r := by omega

theorem plane (c : 0<a) (v : a≤12/31*(X-12*Y-18/5))
    (b : a≤X-33/5) :
    127/20<X-Y ∧ 11*(2*X+13*Y+a)≤37*(X-Y)-54 := by grind

theorem shadow (hi : 11*V≤37*X-54) (a : 127/20<X) (b : W≤V)
    (c : H≤W+6*(54/390)) (u : X≤Y+54/390) :
    127/20-54/390≤Y ∧ 11*H≤37*Y-54+103*(54/390) := by grind

variable {A' B' s' v' m' : Rat}
theorem projection (h : u*X+v≤2*X+15*Y) (b : 0≤B')
    (w : A'*X+B'*Y≤C) :
    (15*A'+B'*(u-2))*X≤15*C-B'*v := by
  have :=Rat.mul_le_mul_of_nonneg_left h b
  grind

theorem move (a : 0<s') (v : 0≤X) (h : s'*f≥2*u-13*v'-t*m')
    (g : s'*G≥ -t*m') (z : P=s'*X) :
    X*(2*u-13*v'-t*m')≤f*P ∧ X*(-t*m')≤G*P := by
  have :=Rat.mul_le_mul_of_nonneg_left h v
  have :=Rat.mul_le_mul_of_nonneg_left g v
  subst P;grind

end E612.Glade
