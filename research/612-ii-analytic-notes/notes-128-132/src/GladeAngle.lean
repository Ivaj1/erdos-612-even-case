import Std
namespace E612.Glade
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {A B D L x y z R p q w r d k s j I b m : Int}
variable {P Q W X Y Z H G J T S U V F C a e f g h l t v u : Rat}

theorem square (a : Rat) : 0≤a*a := by
  by_cases u : 0≤a
  · exact Rat.mul_nonneg u u
  have := Rat.mul_nonneg (show 0≤-a by grind) (show 0≤-a by grind)
  grind

theorem envelope (qq : 0<Q) (ht : Q*t=13) :
    37 ≤ 2*Q+67/5*t ∧ 26≤Q+67/5*t := by
  have a:=square (4*Q-37)
  have c:=square (Q-13)
  constructor <;> apply Rat.le_of_mul_le_mul_left _ qq <;> grind

theorem angle (qq : 0<Q) (ht : Q*t=13)
    (ww : 1≤W) (xx : 0≤X) (xy : t≤2-g) (zw : Z≤W*(2-t))
    (wide : 67/5≤X+Z) :
    39 ≤ X*(2-g)+2*Q+3*W ∧ 29 ≤ X*(2-g)+Q+4*W := by
  have tt : 0≤t := Rat.le_of_mul_le_mul_left (by grind) qq
  have xg := Rat.mul_le_mul_of_nonneg_left xy xx
  have zv := Rat.mul_le_mul_of_nonneg_right zw tt
  have h := Rat.mul_le_mul_of_nonneg_right wide tt
  have k := Rat.mul_nonneg (show 0≤W by grind) (square (t-1))
  have := envelope qq ht
  grind

theorem gain (pp : 1≤P) (ww : 1≤W) (ee : 0≤e) (lo : 16*e≤1)
    (xx : 0≤X) (gx : P*g=X) (gg : g≤2)
    (hc : 0≤C) (cx : C≤1+(2*P-9-2*W)*e)
    (ll : l ≤ P+2*Q+2*W-57+X*(2-g)) :
    (1-e*e)*l + (P*(1-g)*(1-g)+C*(1-g)) ≤
      2*(1+e)*(P+Q+W-27+(9-Q)*e) := by
  have := Rat.mul_nonneg hc (show 0≤g by
    apply Rat.le_of_mul_le_mul_left _ (show 0<P by grind);grind)
  have := congrArg (fun q=>q*g) gx
  have := Rat.mul_nonneg (show 0≤1-16*e by grind) ee
  have := Rat.mul_nonneg (show 0≤W-1 by grind) ee
  have := Rat.mul_nonneg (show 0≤P+2*W-3 by grind) (square e)
  have t0 : 0≤1-e*e := by have := Rat.mul_nonneg (show 0≤1-e by grind) ee;grind
  have cd:=Rat.mul_le_mul_of_nonneg_left ll t0
  have := Rat.mul_nonneg (square e) (Rat.mul_nonneg xx (show 0≤2-g by grind))
  grind

end E612.Glade
