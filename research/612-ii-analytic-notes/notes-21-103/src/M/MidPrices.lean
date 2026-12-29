import MidSharp
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}

abbrev Price := Int → Int → Int
abbrev Charge := Int → Int → Int → Int → Int → Int
def sound (F : Price) (g : Charge) : Prop :=
  ∀ {A B p q w : Int}, legal 9 p q w →
    F (A-3*(q-w)) (B+3*(q-p))-F (A+3*(q-w)) (B-3*(q-p)) ≤ g A B p q w

theorem add {F K : Price} {g h : Charge} (a : sound F g) (b : sound K h) :
    sound (fun A B => F A B+K A B) (fun A B p q w => g A B p q w+h A B p q w) := by
  intro A B p q w i
  have := a (A:=A) (B:=B) i
  have := b (A:=A) (B:=B) i
  dsimp only
  omega

theorem forward (s : legal 9 p q w) :
    8≤2*q-p-w ∧ 11*(q-p)+3*(q-w)≥0 ∧ 11*(q-w)+3*(q-p)≥0 := by
  unfold legal at s;omega

def poly (a b c d A B : Int) :=
  (A-B)*(a+b*(A+B)+c*(A+B)*(A+B)+d*(A-B)*(A-B))
def polyPay (a b c d A B p q w : Int) :=
  -6*(2*q-p-w)*(a+b*(A+B)+c*(A+B)*(A+B)+3*d*(A-B)*(A-B))
  +6*(w-p)*(A-B)*(b+2*c*(A+B))

theorem cubic (a b c d : Int) (hc : 0≤c) (hd : 0≤d) :
    sound (poly a b c d) (polyPay a b c d) := by
  intro A B p q w s
  have := forward s
  have := Int.mul_nonneg (show 0≤2*q-p-w by omega)
    (Int.mul_nonneg hc (sq (w-p)))
  have := Int.mul_nonneg (show 0≤2*q-p-w by omega)
    (Int.mul_nonneg hd (sq (2*q-p-w)))
  unfold poly polyPay
  grind

theorem ramp (x u : Int) (hu : 0≤u) :
    (max 0 (x-u))*(max 0 (x-u))-(max 0 (x+u))*(max 0 (x+u))≤-4*u*max 0 x := by
  have := sq (x+u);have := sq (x-u)
  by_cases l : x≤0
  · rw [show max 0 (x-u)=0 by omega,show max 0 x=0 by omega]
    have := sq (max 0 (x+u));grind
  rw [show max 0 x=x by omega,show max 0 (x+u)=x+u by omega]
  by_cases e : x≤u
  · rw [show max 0 (x-u)=0 by omega];grind
  rw [show max 0 (x-u)=x-u by omega];grind

def bend (a b c A B : Int) := max 0 (a*A-b*B+c)
def spline (a b c e A B : Int) := e*(bend a b c A B*bend a b c A B-bend a b c B A*bend a b c B A)
def splinePay (a b c e A B p q w : Int) :=
  -12*e*((a*(q-w)+b*(q-p))*bend a b c A B+(a*(q-p)+b*(q-w))*bend a b c B A)

theorem oriented {a b : Int} (s : legal 9 p q w)
    (u : 3*a≤11*b) (v : 3*b≤11*a) : 0≤a*(q-w)+b*(q-p) := by
  have i := forward s
  have := Int.mul_nonneg (show 0≤11*b-3*a by omega)
    (show 0≤11*(q-p)+3*(q-w) by omega)
  have := Int.mul_nonneg (show 0≤11*a-3*b by omega)
    (show 0≤11*(q-w)+3*(q-p) by omega)
  grind

theorem hinge (a b c e : Int) (he : 0≤e) (u : 3*a≤11*b) (v : 3*b≤11*a) :
    sound (spline a b c e) (splinePay a b c e) := by
  intro A B p q w i
  have h := oriented i u v
  have h' := oriented i v u
  have l := Int.mul_le_mul_of_nonneg_left
    (ramp (a*A-b*B+c) (3*(a*(q-w)+b*(q-p))) (by omega)) he
  have m := Int.mul_le_mul_of_nonneg_left
    (ramp (a*B-b*A+c) (3*(b*(q-w)+a*(q-p))) (by omega)) he
  unfold spline splinePay bend
  grind

end E612.Mid
