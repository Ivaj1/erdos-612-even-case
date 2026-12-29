import TriShape
namespace E612.TriCase
open Endpoint
open Mini (slip)
set_option maxHeartbeats 4400000
set_option linter.unusedVariables false
variable {p q w Y Z h v e J R y z : Rat}

theorem free (hp : 1≤p) (hw : 1≤w) (hq : 4≤q) (ee : e=1/3)
    (h1 : Y=q*(1+h)) (h0 : -1≤h) (h2 : h≤1)
    (vy : v=Y-15/2+5*e/2) (pv : w*e≤v) (vp : v≤p*e)
    (sl : 0≤slip p q w h e)
    (a : (3*q+4*w)*h*h-4*(v-w*e)*h≤2*J)
    (b : p*h*h+(1+h)*slip p q w h e+(3*q+4*w)*h*h-4*(v-w*e)*h≤2*J)
    (sum : 16≤p+q+w) (qi : q≤7 ∨ q=8 ∨ 9≤q)
    (kick : 8≤q → 0<h → 9≤p+w) (high : Y≤15+(q-7)*e) : 0≤J := by
  subst e
  by_cases z : h≤0
  · have := nn (show 0≤3*q+4*w by grind) (sq h)
    have := nn (show 0≤v-w*(1/3) by grind) (show 0≤-h by grind)
    grind
  have := nn sl (show 0≤1+h by grind)
  rcases (show q≤7 ∨ 8≤q by grind) with l|l
  · have := nn (show 0≤p+4*w-q by grind) (sq h)
    have := nn (show 0≤q*h-v+w*(1/3) by grind) (show 0≤h by grind)
    grind
  have pw := kick l (by grind)
  by_cases hi : 3/4≤h
  · have := nn (show 0≤q by grind) (show 0≤h-3/4 by grind)
    have e8 : q=8 := by grind
    subst q
    have := nn (show 0≤p+4*w-20 by grind) (sq h)
    have := nn (show 0≤8*h+1-v+w*(1/3) by grind) (show 0≤h by grind)
    have := nn (show 0≤h-3/4 by grind) (show 0≤h by grind)
    grind
  have := nn (show 0≤q-8 by grind) (show 0≤1+h-1/3 by grind)
  have := nn (show 0≤p+w-9 by grind) (show 0≤3/4-h by grind)
  have c : (p+w-8)*(1-h)≤slip p q w h (1/3) := by unfold slip;grind
  have := nn (show 0≤slip p q w h (1/3)-(p+w-8)*(1-h) by grind) (show 0≤1+h by grind)
  have := nn (show 0≤p+w-2-3*(v-w*(1/3)) by grind) (show 0≤h by grind)
  have := nn (show 0≤3*q+3*w-27 by grind) (sq h)
  have := sq (h-2/15)
  grind

theorem ramp (hq : 4≤q) (ee : e=1/3) (yr : y*e=Y) (zr : z*e=Z)
    (yh : Y=q*(1+h)) (rk : R=40+w-y-z)
    (est : p+q-15-(q-5)*e+(15-2*q-(q+5)*e)*h+4*w*(1+e)-(3+3*h+4*e)*Z≤2*J)
    (outer : 0≤q*(54*p+162*q-1480+292*w)+(240-46*q)*y+(20*q-18*y)*z) :
    (1+e)*e/48*(200-4*R-48*z)≤J := by
  subst e R Z Y
  have := nn (show 0≤q by grind) (show 0≤2*J-
      (p+q-15-(q-5)*(1/3)+(15-2*q-(q+5)*(1/3))*h+4*w*(1+1/3)-(3+3*h+4*(1/3))*(z*(1/3))) by grind)
  have := congrArg (fun t => t*z) yr
  have := congrArg (fun t => t*q) yr
  apply Rat.le_of_mul_le_mul_left (c:=q) _ (by grind)
  grind
end E612.TriCase
