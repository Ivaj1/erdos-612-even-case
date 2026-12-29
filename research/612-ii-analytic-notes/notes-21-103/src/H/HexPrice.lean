import ThreeTools
namespace E612.Hex
open Endpoint
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {p q w X Y Z g h B v e : Rat}

theorem tangent (hp : 1≤p) (pg : p*g=p-X) :
    p/2-X≤p*g*g/2 := by
  have := nn (show 0≤p by grind) (sq (1-g))
  grind

def slip (p q w h e : Rat) := (p+w-q)*(1-h)+(2*q-18)-(q-6)*e
def middle (q w h v e : Rat) := (3*q/2+2*w)*h*h-2*(v-w*e)*h

theorem splitCost (hp : 1≤p) (hw : 1≤w) (he : 0≤e)
    (g1 : p*g=p-X) (h1 : Y=q*(1+h)) (x0 : 0≤X)
    (h0 : -1≤h) (hg : h≤g) (hb : h≤B)
    (tr : X+Y+w*(1-B)=18+(q-6)*e) (pv : 0≤v) :
    0≤slip p q w h e ∧
    middle q w h v e≤price p q w X g h B v e ∧
    p/2-X*(1+h)/2+middle q w h v e≤price p q w X g h B v e ∧
    3*p/8-X/2+middle q w h v e≤price p q w X g h B v e ∧
    p*h*h/2+(1+h)*slip p q w h e/2+middle q w h v e≤price p q w X g h B v e := by
  have t := tail w h B e hw he h0 hb
  have c := cross X v g h (by grind) hg
  have a := nn (show 0≤p by grind) (sq g)
  have s := nn (show 0≤p by grind) (sq (g-1/2))
  have b := nn pv (show 0≤g-h by grind)
  have u := nn (show 0≤p by grind) (show 0≤g-h by grind)
  have u' := nn (show 0≤w by grind) (show 0≤B-h by grind)
  have u0 := nn (show 0≤1+h by grind) u'
  have j := nn x0 (show 0≤g-h by grind)
  have := congrArg (fun t => t*g) g1
  have := congrArg (fun t => t*h) g1
  have := congrArg (fun t => t*h) h1
  have := congrArg (fun t => t*h) tr
  unfold price slip middle;grind

theorem bound (hp : 1≤p) (hq : 5≤q) (hw : 1≤w)
    (he : 0<e) (ee : 16*e≤1)
    (g1 : p*g=p-X) (h1 : Y=q*(1+h)) (x0 : 0≤X)
    (h0 : -1≤h) (h2 : h≤1) (hg : h≤g) (hb : h≤B)
    (b : X+Y≤18+(q-7)*e) (vy : v=Y-9+3*e) (pv : w*e≤v) (vp : v≤p*e)
    (tr : X+Y+w*(1-B)=18+(q-6)*e)
    (qi : q≤8 ∨ q=9 ∨ 10≤q) (wi : p+w≤9 ∨ 10≤p+w) (pi : p≤8 ∨ 9≤p)
    (ti : p+w+q≤18 ∨ 19≤p+w+q) (qj : q≤6 ∨ q=7 ∨ 8≤q) :
    0≤price p q w X g h B v e ∧ 2*(p-8)/9≤price p q w X g h B v e := by
  have e0 := Rat.le_of_lt he
  have := nn (show 0≤w-1 by grind) e0
  have := nn (show 0≤w by grind) e0
  have := nn (show 0≤p by grind) e0
  have := nn (show 0≤q by grind) e0
  have := nn (show 0≤p by grind) (show 0≤1-16*e by grind)
  obtain ⟨s,a,c,d,j⟩ := splitCost hp hw e0 g1 h1 x0 h0 hg hb tr (show 0≤v by grind)
  have := nn (show 0≤3*q+4*w by grind) (sq h)
  have := nn (show 0≤p by grind) (sq h)
  have := nn s (show 0≤1+h by grind)
  have := sq h
  unfold middle at *
  have := congrArg (fun u => u*h) vy
  have := congrArg (fun u => u*h) h1
  have j0 : p+w+q-18-(q-6)*e+(18-2*q+(4*w-q-6)*e)*h+3*w*h*h≤
      2*price p q w X g h B v e := by unfold slip at j;grind
  by_cases l : h≤0
  · have := nn (show 0≤v-w*e by grind) (show 0≤-h by grind)
    have := nn (show 0≤q by grind) (show 0≤-h by grind)
    have q9 : 9≤q := by grind
    have := nn (show 0≤q-9 by grind) (show 0≤1-e by grind)
    have := nn (show 0≤q-9 by grind) (show 0≤-h by grind)
    have := nn (show 0≤q+2 by grind) (nn e0 (show 0≤-h by grind))
    have := nn (show 0≤w-1 by grind) (show 0≤1+4*e*h by
      have := nn e0 (show 0≤1+h by grind);grind)
    have := nn (show 0≤w by grind) (sq h)
    grind
  have := nn (show 0≤q by grind) (show 0≤h by grind)
  have := nn (show 0≤w-1 by grind) (sq h)
  have := nn (show 0≤w-1 by grind) (nn e0 (show 0≤h by grind))
  have := nn (show 0≤h by grind) (show 0≤1-16*e by grind)
  have := nn (show 0≤1-h by grind) e0
  have j1 : p+q-17-(q-6)*e+(18-2*q-(q+2)*e)*h+3*h*h≤
      2*price p q w X g h B v e := by grind
  by_cases u : q≤8
  · have := nn (show 0≤8-q by grind) e0
    have := nn (show 0≤8-q by grind) (show 0≤h by grind)
    have := nn (show 0≤8-q by grind) (sq h)
    have := nn (show 0≤8-q by grind) (nn e0 (show 0≤h by grind))
    have := nn e0 (show 0≤h by grind)
    have := nn (show 0≤1-h by grind) (show 0≤h by grind)
    have := nn (show 0≤p-1 by grind) (sq h)
    have := nn (show 0≤q*h+q-9+2*e-v+w*e by grind) (show 0≤h by grind)
    have := nn (show 0≤9-q by grind) (show 0≤h by grind)
    have fr : 0≤price p q w X g h B v e := by grind
    have u1 : 19≤p+w+q := by
      by_cases k : p+w+q≤18
      · have := nn (show 0≤18-q-p-w by grind) (show 0≤1-h by grind)
        have := nn (show 0≤q-5 by grind) e0
        unfold slip at s;grind
      grind
    have := nn (show 0≤q-5 by grind) e0
    by_cases r : q≤6
    · have := nn (show 0≤6-q by grind) (show 0≤h by grind)
      grind
    by_cases k : q=7
    · subst q;grind
    grind
  have q9 : 9≤q := by grind
  have := nn (show 0≤q-9 by grind) e0
  have := nn (show 0≤q-9 by grind) (show 0≤1-16*e by grind)
  have := nn (show 0≤q-9 by grind) (show 0≤h by grind)
  have := nn (show 0≤q-9 by grind) (nn e0 (show 0≤1-h by grind))
  by_cases ph : p≤8
  · have e9 : q=9 := by grind
    subst q
    have := nn (show 0≤p+w-10 by
      by_cases l : p+w≤9
      · have := nn (show 0≤9-p-w by grind) (show 0≤1-h by grind);unfold slip at s;grind
      grind) (show 0≤1-h by grind)
    have := nn s (show 0≤h by grind)
    have := nn (show 0≤p*e-v+w*e by grind) (show 0≤h by grind)
    have := nn (show 0≤8-p by grind) e0
    have := nn (show 0≤p*e by grind) (show 0≤1/25-h by grind)
    unfold slip at *;grind
  by_cases hh : h≤2/5
  · have := nn (show 0≤q-9 by grind) (show 0≤2/5-h by grind)
    grind
  have := nn (show 0≤q-9 by grind) (show 0≤1-h by grind)
  grind
end E612.Hex
