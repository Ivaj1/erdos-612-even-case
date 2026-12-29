import WaterSum
namespace E612.Spray
open Endpoint Harbor Inlet
set_option maxHeartbeats 7300000
set_option linter.unusedVariables false
variable {p q w X Y Z g h v e J a b K D C A U F P j t B L M : Rat}

theorem sharp (ht : 7≤t) (he : 0≤e) (ee : 16*e≤1) (hq : 0<q)
    (hw : 1≤w) (yh : Y=q*(1+h)) (dh : 3*t-t*e≤2*Y)
    (cap : Y≤3*t-t*e+(w-1)*e)
    (hh : h≤1) (z0 : 0≤Z)
    (est : p+q-3*t-(q-t)*e+(3*t-2*q-(q+t)*e)*h+4*w*(1+e)-(3+3*h+4*e)*Z≤2*J) :
    p+4+4*e-3/5*(3*t-t*e)-(6+4*e)*Z≤2*J := by
  have := nn (show 0≤t-7 by grind) he
  have := nn (show 0≤t-7 by grind) (show 0≤1/16-e by grind)
  have b := Water.rootAll hq (by grind) dh cap he hw ee yh
  have := nn (show 0≤1-h by grind) z0
  have := nn (show 0≤w-1 by grind) he
  have := congrArg (fun t => e*t) yh
  grind

end E612.Spray
