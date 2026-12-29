import PilotPick
namespace E612.Pilot
open Endpoint Harbor Inlet
set_option maxHeartbeats 7300000
set_option linter.unusedVariables false
variable {p q w X Y Z g h v e J a b K D C A U F P j t B L M O : Rat}


theorem raw (he : 0≤e) (ee : 16*e≤1) (hq : 6≤q)
    (hw : 1≤w) (yh : Y=q*(1+h)) (yx : Y=U+e*(w-1))
    (z0 : Z≤27) (D0 : 0≤3*t-t*e)
    (pl : P≤p+w-1) (m : 3*t+1≤p+q+w)
    (est : p+q-3*t-(q-t)*e+(3*t-2*q-(q+t)*e)*h+4*w*(1+e)-(3+3*h+4*e)*Z≤2*J) :
    max P (3*t-q)+3*q+U*(3*t-t*e-3*Z)/q+4*(1+e)
      -2*(3*t-t*e)-(2+e)*U-4*e*Z≤2*J := by
  have wa := nn (show 0≤w-1 by grind) he
  have := nn he (show 0≤1-16*e by grind)
  have l : 0≤q*(3+4*e-(2+e)*e)+e*(3*t-t*e-3*Z) := by
    have := nn (show 0≤q-6 by grind) (show 0≤3+4*e-(2+e)*e by grind)
    have := nn he (show 0≤3*t-t*e-3*Z+81 by grind)
    grind
  have := nn l (show 0≤w-1 by grind)
  have := Rat.div_mul_cancel (a:=U*(3*t-t*e-3*Z)) (b:=q) (by grind)
  have u := congrArg (fun x => x*(3*t-t*e-3*Z)) yh
  have := congrArg (fun x => x*(3*t-t*e-3*Z)) yx
  have := congrArg (fun x => e*x) yh
  have := congrArg (fun x => (2+e)*q*x) yh
  have := congrArg (fun x => (2+e)*q*x) yx
  have := Rat.mul_le_mul_of_nonneg_left est (show 0≤q by grind)
  have := Rat.mul_le_mul_of_nonneg_left (show max P (3*t-q)≤p+w-1 by simp only [Rat.max_def];grind)
    (show 0≤q by grind)
  apply Rat.le_of_mul_le_mul_left (c:=q) _ (by grind)
  grind
end E612.Pilot
