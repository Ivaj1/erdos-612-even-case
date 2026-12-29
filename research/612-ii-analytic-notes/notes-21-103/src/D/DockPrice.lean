import ThreeTools
namespace E612.Dock
open Endpoint
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {p q w X Y Z g h B v e J : Rat}

def slip (p q w h e : Rat) := (p+w-q)*(1-h)+(2*q-18)-(q-6)*e

theorem estimate (hp : 1≤p) (hw : 1≤w) (he : 0≤e)
    (g1 : p*g=p-X) (h1 : Y=q*(1+h)) (x0 : 0≤X) (wB : w*B=w-Z)
    (h0 : -1≤h) (hg : h≤g) (hb : h≤B)
    (tr : X+Y+Z=18+(q-6)*e) (pv : 0≤v) (vy : v=Y-9+3*e)
    (j : J=price p q w X g h B v e) :
    0≤slip p q w h e ∧
    (3*q+4*w)*h*h-4*(v-w*e)*h≤2*J ∧
    p*h*h+(1+h)*slip p q w h e+(3*q+4*w)*h*h-4*(v-w*e)*h≤2*J ∧
    p+q-18-(q-6)*e+(18-2*q-(q+6)*e)*h+4*w*(1+e)-(3+3*h+4*e)*Z≤2*J := by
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

theorem free (hp : 1≤p) (hw : 1≤w) (hq : 5≤q) (he : 0≤e) (ee : 6*e≤1)
    (h1 : Y=q*(1+h)) (h2 : h≤1)
    (pv : w*e≤v) (vp : v≤p*e) (vy : v=Y-9+3*e)
    (sum : 19≤p+q+w) (qi : q≤8 ∨ q=9 ∨ 10≤q)
    (lo : 0≤slip p q w h e)
    (e1 : (3*q+4*w)*h*h-4*(v-w*e)*h≤2*J)
    (e2 : p*h*h+(1+h)*slip p q w h e+(3*q+4*w)*h*h-4*(v-w*e)*h≤2*J) :
    0≤J := by
  by_cases neg : h≤0
  · have := nn (show 0≤3*q+4*w by grind) (sq h)
    have := nn (show 0≤v-w*e by grind) (show 0≤ -h by grind)
    grind
  have u := nn (show 0≤w-1 by grind) he
  have f := nn (show 0≤w-1 by grind) (sq h)
  have j := nn (show 0≤w-1 by grind) he
  have g := nn u (show 0≤h by grind)
  have k := nn (show 0≤1-6*e by grind) (show 0≤h by grind)
  have z := nn (show 0≤w-1 by grind) (show 0≤h by grind)
  have l := congrArg (fun t => t*h) vy
  have m := congrArg (fun t => t*h) h1
  have a := sq h
  have low : p+w+q-18-(q-6)*e+(18-2*q+(4*w-q-6)*e)*h+3*w*h*h≤2*J := by
    unfold slip at e2;grind
  rcases qi with q0|rfl|q1
  · have := nn (show 0≤p+4*w-q by grind) (sq h)
    have := nn (show 0≤1+h by grind) lo
    have := nn (show 0≤8-q by grind) (show 0≤h by grind)
    have := nn (show 0≤e by grind) (show 0≤h by grind)
    grind
  · have := sq (h-11/36)
    grind
  have := nn (show 0≤q by grind) (show 0≤h by grind)
  have : 3≤p := by
    by_cases a : p≤3
    · have := nn (show 0≤3-p by grind) he;grind
    grind
  have := nn (show 0≤p-3 by grind) (show 0≤1-6*e by grind)
  have := nn (show 0≤q-6 by grind) (show 0≤1-6*e by grind)
  have := nn (show 0≤q+2 by grind) k
  have := nn (show 0≤q-10 by grind) (show 0≤h by grind)
  grind
end E612.Dock
