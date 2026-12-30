import GladeFaces
namespace E612.Dove
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r t p q w x y z b u g i n k R H P W D A L E F M V J C B a s d j m v l o : Int}
variable {e g' P' Q' W' X Y Z C' α β τ d' v' k' j' : Rat}

theorem localSize (hr : 360≤r) (h : B≤A) (a : 14*r-28≤A+B)
    (b : 2*A+B≤27*r-9) (d : x=A+q-w) (q0 : 7≤q) (w0 : 1≤w)
    (c : 2*q+3*w≤43) (e : y≥13*r+w) (f : q*B+w*y≤2*r*q*w) :
    139*r≤10*(x+B) ∧ 6*r≤x ∧ x≤14*r ∧ (w=1 → 12≤q) := by
  refine ⟨by omega,by omega,by omega,?_⟩
  rintro rfl
  by_cases j : q≤11
  · have g : 0≤2*r-B := by
      by_cases u : 2*r<B
      · have :=Int.mul_le_mul_of_nonneg_left (Int.le_of_lt u) (show 0≤q by omega)
        grind
      omega
    have :=Int.mul_le_mul_of_nonneg_right j g
    grind
  omega

theorem payment (h : 7≤Q') (x : 0≤X) (w : 1≤W')
    (t : Q'*τ=13) (t0 : τ≤2-g') (zw : Z≤W'*(2-τ))
    (wide : 139/10≤X+Z)
    (split : 2≤W' ∨ W'=1 ∧ (14≤Q' ∨ 12≤Q' ∧ Q'≤13))
    (hi : X≤14) (p0 : 17≤P') (eq : P'*g'=X) :
    42≤X*(2-g')+2*Q'+3*W' := by
  have u : 0≤τ := Rat.le_of_mul_le_mul_left (by grind) (show 0<Q' by grind)
  have :=Rat.mul_le_mul_of_nonneg_left t0 x
  have :=Rat.mul_le_mul_of_nonneg_right zw u
  have :=Rat.mul_le_mul_of_nonneg_right wide u
  have := Rat.mul_nonneg (show 0≤W' by grind) (Glade.square (τ-1))
  rcases split with a|⟨a,b|b⟩
  · have v : 38≤2*Q'+139/10*τ := by
      apply Rat.le_of_mul_le_mul_left _ (show 0<Q' by grind)
      have :=Glade.square (2*Q'-19)
      grind
    grind
  · have v : 40≤2*Q'+139/10*τ := by
      apply Rat.le_of_mul_le_mul_left _ (show 0<Q' by grind)
      have :=Rat.mul_nonneg (show 0≤Q'-14 by grind) (show 0≤2*Q'-12 by grind)
      grind
    grind
  · have a1 : 1≤τ := Rat.le_of_mul_le_mul_left (by grind) (show 0<Q' by grind)
    have a2 : g'≤14/17 := Rat.le_of_mul_le_mul_left (by grind) (show 0<P' by grind)
    rw [a] at zw
    have a3 : 129/10≤X := by grind
    have :=Rat.mul_le_mul_of_nonneg_left a2 x
    grind

theorem pay (v : 0≤e) (w : e≤1/360) (h : 1/5≤g') (g0 : X=P'*g')
    (c0 : 0≤C') (c1 : C'≤1+31*e) (m : 18≤P'+W') (l : 16≤P'-W')
    (q0 : Q'≤20) (u : 42≤X*(2-g')+2*Q'+3*W') :
    3*(1-e*e)+P'*(1-g')*(1-g')+C'*(1-g')≤
    2*(1+e)*(P'+Q'+W'-27+(9-Q')*e) := by
  have :=Rat.mul_le_mul_of_nonneg_left h c0
  have :=Rat.mul_le_mul_of_nonneg_right m v
  have :=Rat.mul_le_mul_of_nonneg_right q0 (Rat.mul_nonneg v v)
  have :=Rat.mul_le_mul_of_nonneg_right w v
  have :=congrArg (fun x=>x*g') g0
  grind
end E612.Dove
