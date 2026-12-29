import ThreeTools
namespace E612.Mini
open Endpoint
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {p q w X Y Z g h B v e J : Rat}

def slip (p q w h e : Rat) := (p+w-q)*(1-h)+(2*q-15)-(q-5)*e

theorem estimate (hp : 1≤p) (hw : 1≤w) (he : 0≤e)
    (g1 : p*g=p-X) (h1 : Y=q*(1+h)) (x0 : 0≤X) (wB : w*B=w-Z)
    (h0 : -1≤h) (hg : h≤g) (hb : h≤B)
    (tr : X+Y+Z=15+(q-5)*e) (pv : 0≤v) (vy : v=Y-15/2+5*e/2)
    (j : J=price p q w X g h B v e) :
    0≤slip p q w h e ∧
    (3*q+4*w)*h*h-4*(v-w*e)*h≤2*J ∧
    p*h*h+(1+h)*slip p q w h e+(3*q+4*w)*h*h-4*(v-w*e)*h≤2*J ∧
    p+q-15-(q-5)*e+(15-2*q-(q+5)*e)*h+4*w*(1+e)-(3+3*h+4*e)*Z≤2*J := by
  have t := tail w h B e hw he h0 hb
  have c := cross X v g h (by grind) hg
  have a := nn (show 0≤p by grind) (sq g)
  have b := nn pv (show 0≤g-h by grind)
  have u := nn (show 0≤p by grind) (show 0≤g-h by grind)
  have u' := nn (show 0≤w by grind) (show 0≤B-h by grind)
  have u0 := nn (show 0≤1+h by grind) u'
  have j' := nn x0 (show 0≤g-h by grind)
  have := congrArg (fun t => t*g) g1
  have := congrArg (fun t => t*h) g1
  have := congrArg (fun t => t*h) h1
  have := congrArg (fun t => t*h) tr
  have := congrArg (fun t => t*h) wB
  have := congrArg (fun t => t*e) wB
  have := congrArg (fun t => t*h) vy
  subst J;unfold price slip;grind

theorem free (hp : 1≤p) (hw : 1≤w) (hq : 4≤q) (he : 0≤e) (ee : 4*e≤1)
    (h1 : Y=q*(1+h)) (h0 : -1≤h) (h2 : h≤1)
    (vy : v=Y-15/2+5*e/2) (pv : w*e≤v) (vp : v≤p*e)
    (sl : 0≤slip p q w h e)
    (a : (3*q+4*w)*h*h-4*(v-w*e)*h≤2*J)
    (b : p*h*h+(1+h)*slip p q w h e+(3*q+4*w)*h*h-4*(v-w*e)*h≤2*J)
    (sum : 16≤p+q+w) (qi : q≤7 ∨ q=8 ∨ 9≤q) : 0≤J := by
  by_cases z : h≤0
  · have := nn (show 0≤3*q+4*w by grind) (sq h)
    have := nn (show 0≤v-w*e by grind) (show 0≤-h by grind)
    grind
  have := nn (show 0≤w-1 by grind) he
  have := nn sl (show 0≤1+h by grind)
  rcases (show q≤7 ∨ 8≤q by grind) with l|l
  · have := nn (show 0≤p+4*w-q by grind) (sq h)
    have := nn (show 0≤q*h-v+w*e by grind) (show 0≤h by grind)
    grind
  have := nn (show 0≤q-8 by grind) (show 0≤1+h-e by grind)
  have := nn (show 0≤q by grind) (show 0≤h by grind)
  have t : 8≤p+w := by
    by_cases k : p+w<8
    · have := nn (show 0≤7-p by grind) he;grind
    grind
  have := nn (show 0≤p+w-8 by grind) (show 0≤1-h by grind)
  have c : 1/4+(p+w-8)*(1-h)≤slip p q w h e := by unfold slip;grind
  have := nn (show 0≤slip p q w h e-1/4-(p+w-8)*(1-h) by grind) (show 0≤1+h by grind)
  have := nn (show 0≤p+w-2 by grind) (show 0≤1-4*e by grind)
  have := nn (show 0≤p+w-2-4*(v-w*e) by
    have := nn (show 0≤w-1 by grind) he;grind) (show 0≤h by grind)
  have := nn (show 0≤3*q+3*w-27 by grind) (sq h)
  have := sq (h-23/280)
  grind
end E612.Mini
