import ThreeTools
namespace E612.Harbor
open Endpoint
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
set_option linter.unusedVariables false
variable {p q w X Y Z g h B v e J t C : Rat}
def slip (t p q w h e : Rat) := (p+w-q)*(1-h)+(2*q-3*t)-(q-t)*e

theorem estimate (hp : 1≤p) (hw : 1≤w) (he : 0≤e)
    (g1 : p*g=p-X) (h1 : Y=q*(1+h)) (x0 : 0≤X) (wB : w*B=w-Z)
    (h0 : -1≤h) (hg : h≤g) (hb : h≤B)
    (tr : X+Y+Z=3*t+(q-t)*e) (pv : 0≤v) (vy : v=Y-3*t/2+t*e/2)
    (j : J=price p q w X g h B v e) :
    0≤slip t p q w h e ∧
    (3*q+4*w)*h*h-4*(v-w*e)*h≤2*J ∧
    p*h*h+(1+h)*slip t p q w h e+(3*q+4*w)*h*h-4*(v-w*e)*h≤2*J ∧
    p+q-3*t-(q-t)*e+(3*t-2*q-(q+t)*e)*h+4*w*(1+e)-(3+3*h+4*e)*Z≤2*J := by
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


def Types (t C : Rat) : Prop := t=7 ∧ C=10 ∨ t=8 ∧ C=12 ∨ t=9 ∧ C=27/2

def Lower (t C p q w J : Rat) : Prop :=
  0≤J ∧ p+w-C≤5*J

theorem down (hp : 1≤p) (hw : 1≤w) (hq : 6≤q) (he : 0≤e) (ee : 16*e≤1)
    (pv : w*e≤v) (hn : h≤0) (qh : 3*t≤2*q)
    (ty : Types t C) (sum : 3*t+1≤p+q+w)
    (e1 : (3*q+4*w)*h*h-4*(v-w*e)*h≤2*J)
    (e2 : p*h*h+(1+h)*slip t p q w h e+(3*q+4*w)*h*h-4*(v-w*e)*h≤2*J) :
    Lower t C p q w J := by
  have z := nn (show 0≤3*q+4*w by grind) (sq h)
  have a := nn (show 0≤v-w*e by grind) (show 0≤ -h by grind)
  have b := nn (show 0≤2*q-3*t by grind) (sq (4*h+1))
  have d := nn (show 0≤w by grind) (sq h)
  have kt : t≤q := by unfold Types at ty;grind
  have := nn (show 0≤q-t by grind) (show 0≤1-16*e by grind)
  have := nn (nn (show 0≤q-t by grind) he) (show 0≤ -h by grind)
  have := nn (show 0≤t by unfold Types at ty;grind) (sq h)
  unfold slip at e2
  unfold Lower; unfold Types at ty
  grind

theorem positive (hw : 1≤w) (he : 0≤e) (hh : 0≤h)
    (h1 : Y=q*(1+h)) (vy : v=Y-3*t/2+t*e/2)
    (e2 : p*h*h+(1+h)*slip t p q w h e+(3*q+4*w)*h*h-4*(v-w*e)*h≤2*J) :
    p+q+w-3*t-(q-t)*e+(3*t-2*q-(q+t-4)*e)*h+3*h*h≤2*J := by
  have := nn (show 0≤w-1 by grind) (sq h)
  have := nn (nn (show 0≤w-1 by grind) he) hh
  have := congrArg (fun i => i*h) vy
  have := congrArg (fun i => i*h) h1
  unfold slip at e2
  grind
end E612.Harbor
