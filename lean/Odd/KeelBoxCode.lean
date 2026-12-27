import Std

/-! Integer-only half of the endpoint certificate. Dimensions p and q are
integral. The cuts in the two scaled normalized gaps are closed at both ends. -/
namespace E612.Odd.Keel.Boxes
set_option maxHeartbeats 64000000

inductive Shape where
  | leaf
  | P (m : Nat) (s t : Shape)
  | Q (m : Nat) (s t : Shape)
  | U (m : Int) (s t : Shape)
  | V (m : Int) (s t : Shape)

def leafTest (strong : Bool) (a b c d i j k l : Int) : Bool :=
  let C : Int := 4096
  let x := a*(C-j)
  let y := c*(C-l)
  let u := max (max i 0) (-j)
  let v := max (max k 0) (-l)
  let left := 1764*(a*u*u+3*c*v*v) - 84*max (l*42) (-2*b*k) * C +
     1764*max 0 (2*x+2*y-27*C)*max 0 (i+k)
  let extra := max (-2*max b d*C*C)
     (7056*C*C-4*(43*C-42*k)*max 0 (1134*C+d*C-42*(x+y)))
  let rhs := if strong then 602*max (max 0 (b+d-28)) (2*b-28)*C*C else 0
  decide (j+l<0 ∨ (if strong then max (2*b) (b+d) ≤ 28 else max b d ≤ 14) ∨
    80*d*(C-k)<(if strong then 1054 else 1040)*C ∨ 42*x>567*C+d*C ∨
    42*y>567*C+b*C ∨ 42*(x+y)>1134*C+d*C ∨ rhs ≤ left+extra)

def verify (s : Bool) (a b c d : Nat) (i j k l : Int) : Shape → Bool
  | .leaf => leafTest s a b c d i j k l
  | .P n t v => verify s a n c d i j k l t && verify s (n+1) b c d i j k l v
  | .Q n t v => verify s a b c n i j k l t && verify s a b (n+1) d i j k l v
  | .U n t v => verify s a b c d i n k l t && verify s a b c d n j k l v
  | .V n t v => verify s a b c d i j k n t && verify s a b c d i j n l v

def Covered (s : Bool) := ∃ t, verify s 1 127 7 127 (-4096) 4096 (-4096) 4096 t = true

end E612.Odd.Keel.Boxes
