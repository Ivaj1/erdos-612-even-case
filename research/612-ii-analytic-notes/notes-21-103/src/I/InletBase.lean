import InletQuad
namespace E612.Inlet
open Endpoint
set_option maxHeartbeats 7300000
set_option linter.unusedVariables false
variable {p q w X Y Z g h v e J a b K D C A U F P j t B L M : Rat}


theorem mix (m : Modes t a) (he : 0≤e) (ee : 16*e≤1)
    (hq : 6≤q) (hw : 1≤w) (alt : 3*t+1≤p+q+w) (hj : j≤p)
    (yh : Y=q*(1+h)) (ye : Y=3*t/2+(j-t/2)*e)
    (z0 : 0≤Z) (z1 : Z≤w*(1-h)) (hi : h≤1)
    (est : p+q-3*t-(q-t)*e+(3*t-2*q-(q+t)*e)*h+4*w*(1+e)-(3+3*h+4*e)*Z≤2*J) :
    a*(j-1)-4*Z≤2*J := by
  obtain ⟨j0,j1⟩ := coefficients m he ee
  have u := nn (show 0≤w-1 by grind) he
  have := congrArg (fun t => e*t) yh
  by_cases h0 : 0≤1-4*e-3*h
  · have := nn h0 z0
    have := value (P:=p+w-1) m he ee hq (by grind) (by grind) yh ye j0
    grind
  have := nn (show 0≤3*h+4*e-1 by grind) (show 0≤w*(1-h)-Z by grind)
  have := nn (show 0≤w-1 by grind) (nn (show 0≤1-4*e by grind) (show 0≤1-h by grind))
  have := nn (show 0≤w-1 by grind) (sq (h-1/2))
  have := sq (h-1/3)
  have := value (P:=p+w-1) m he ee hq (by grind) (by grind) yh ye j1
  grind

def den (T : Int) : Rat := 2*(T:Rat)-4

theorem selection {T : Int} (u : Harbor.tier T) : Modes T (4/den T) ∧ 0<den T := by
  rcases u with rfl|rfl|rfl <;> unfold Modes den <;> decide +kernel
end E612.Inlet
