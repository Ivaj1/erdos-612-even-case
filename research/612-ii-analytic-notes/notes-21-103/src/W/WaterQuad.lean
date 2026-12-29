import InletSum
namespace E612.Water
open Endpoint Harbor Inlet
set_option maxHeartbeats 7300000
set_option linter.unusedVariables false
variable {p q w X Y Z g h v e J a b K D C A U F P j t B L M : Rat}


theorem root (d : 0≤D) (lo : D≤2*Y) (hi : Y≤D) :
    (33*Y/16+7*D/5)^2≤12*D*Y := by
  have := nn (show 0≤2*Y-D by grind) (show 0≤D-Y by grind)
  have := nn d (show 0≤2*Y-D by grind)
  have := nn d (show 0≤D-Y by grind)
  grind

theorem rootPay (a : 0<q) (d : 0≤D) (lo : D≤2*Y) (hi : Y≤D) (b : D*Y≤q*B) :
    33*Y/16+7*D/5≤3*q+B := by
  have := root d lo hi
  have := sq (6*q-33*Y/16-7*D/5)
  apply Rat.le_of_mul_le_mul_left _ a
  grind

theorem rootAll (a : 0<q) (d : 0≤D) (lo : D≤2*Y) (hi : Y≤D+(w-1)*e)
    (e0 : 0≤e) (hw : 1≤w) (ee : 16*e≤1) (b : Y=q*(1+h)) :
    (2+e)*Y+7*D/5≤3*q+D*(1+h)+(w-1)/7 := by
  have bd := congrArg (fun v => D*v) b
  have := nn (show 0≤1/16-e by grind) (show 0≤Y by grind)
  have := nn (show 0≤w-1 by grind) (show 0≤1/16-e by grind)
  by_cases yz : Y≤D
  · have := rootPay (B:=D*(1+h)) a d lo yz (by grind);grind
  have := nn d (show 0≤Y-D by grind)
  have := rootPay (B:=D*(1+h)) (Y:=D) a d (by grind) (by grind) (by grind)
  grind

theorem deepRaw (ht : 7≤t) (he : 0≤e) (ee : 16*e≤1) (hq : 0<q)
    (hw : 1≤w) (yh : Y=q*(1+h)) (dh : 3*t-t*e≤2*Y)
    (cap : Y≤3*t-t*e+(w-1)*e)
    (hh : -1≤h) (z1 : Z≤w*(1-h))
    (est : p+q-3*t-(q-t)*e+(3*t-2*q-(q+t)*e)*h+4*w*(1+e)-(3+3*h+4*e)*Z≤2*J) :
    p+4/5*(w-1)+1-9*t/5+4*e≤2*J := by
  have := nn (show 0≤t-7 by grind) he
  have := nn (show 0≤t-7 by grind) (show 0≤1/16-e by grind)
  have b := rootAll hq (by grind) dh cap he hw ee yh
  have := nn (show 0≤3+3*h+4*e by grind) (show 0≤w*(1-h)-Z by grind)
  have := nn he (show 0≤1-16*e by grind)
  have := sq (3*h+2*e)
  have u : 0≤3*h*h+4*e*h+e/12 := by grind
  have := nn u (show 0≤w-1 by grind)
  have := nn (show 0≤w-1 by grind) (show 0≤1/16-e by grind)
  have := congrArg (fun t => e*t) yh
  grind
end E612.Water
