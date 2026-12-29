import ThreeTools
namespace E612.Six
open Endpoint
set_option maxHeartbeats 4400000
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
    (he : 0<e) (ee : 64*e≤1)
    (g1 : p*g=p-X) (h1 : Y=q*(1+h)) (x0 : 0≤X)
    (h0 : -1≤h) (h2 : h≤1) (hg : h≤g) (hb : h≤B)
    (b : X+Y≤18+(q-7)*e) (vy : v=Y-9+3*e) (pv : w*e≤v) (vp : v≤p*e)
    (tr : X+Y+w*(1-B)=18+(q-6)*e)
    (qi : q≤6 ∨ (7≤q ∧ q≤8) ∨ q=9 ∨ 10≤q) (wi : p+w≤9 ∨ 10≤p+w) :
    0≤price p q w X g h B v e ∧ (p-10)/4≤price p q w X g h B v e := by
  have e0 := Rat.le_of_lt he
  have := nn (show 0≤w-1 by grind) e0
  have := nn (show 0≤w by grind) e0
  obtain ⟨s,a,c,d,j⟩ := splitCost hp hw e0 g1 h1 x0 h0 hg hb tr (show 0≤v by grind)
  have := nn (show 0≤3*q+4*w by grind) (sq h)
  have := nn (show 0≤p by grind) (sq h)
  have := nn s (show 0≤1+h by grind)
  unfold middle at *
  by_cases l : h≤0
  · have := nn (show 0≤v-w*e by grind) (show 0≤-h by grind)
    have := nn (show 0≤q by grind) (show 0≤-h by grind)
    have := nn (show 0≤q by grind) (show 0≤1-64*e by grind)
    have : 9≤q := by grind
    by_cases u : -1/2≤h
    · have := nn (show 0≤q-9 by grind) (show 0≤1+h-e by grind)
      have := nn (show 0≤19/2-9*h-X by grind) (show 0≤1+h by grind)
      have := sq (h-1/36)
      grind
    have := nn (show 0≤q by grind) (show 0≤1+h by grind)
    have := nn (show 0≤q by grind) (nn (show 0≤-1/2-h by grind) (show 0≤1/2-h by grind))
    have := nn x0 (show 0≤-1/2-h by grind)
    have := nn (show 0≤w by grind) (sq h)
    grind
  have := nn (show 0≤q by grind) (show 0≤h by grind)
  have := nn (show 0≤w-1 by grind) (sq h)
  have := nn (show 0≤w-1 by grind) (nn (show 0≤1-h by grind) (show 0≤1+h by grind))
  have := nn (show 0≤q*h+q-9+2*e-v+w*e by grind) (show 0≤h by grind)
  have := sq h
  by_cases u : q≤8
  · have := nn (show 0≤8-q by grind) e0
    have := nn (show 0≤8-q by grind) (show 0≤h by grind)
    have := nn (show 0≤8-q by grind) (sq h)
    have := nn (show 0≤8-q by grind) (nn e0 (show 0≤h by grind))
    have := nn e0 (show 0≤h by grind)
    have := nn (show 0≤1-64*e by grind) (show 0≤h by grind)
    have := nn (show 0≤1-h by grind) (show 0≤h by grind)
    have := nn (show 0≤p-1 by grind) (sq h)
    have := nn (show 0≤9-q by grind) (show 0≤h by grind)
    have fr : 0≤price p q w X g h B v e := by grind
    refine ⟨fr,?_⟩
    by_cases pt : p≤10
    · grind
    by_cases qt : 7≤q
    · unfold slip at j;grind
    have := nn (show 0≤6-q by grind) (show 0≤h by grind)
    have := nn (show 0≤6-q by grind) e0
    have := nn (show 0≤q-4 by
      have := nn (show 0≤q by grind) (show 0≤1-h by grind);grind) (show 0≤1-h by grind)
    unfold slip at j;grind
  have q9 : 9≤q := by grind
  have := nn (show 0≤p by grind) (show 0≤1-64*e by grind)
  have := nn (show 0≤p*e-v+w*e by grind) (show 0≤h by grind)
  have := nn (show 0≤p by grind) (nn e0 (show 0≤1-h by grind))
  by_cases ph : 10≤p
  · have := nn (show 0≤q-9 by grind) (show 0≤1+h-e by grind)
    have := nn (show 0≤9+1/32-9*h-X by grind) (show 0≤1+h by grind)
    grind
  have e9 : q=9 := by grind
  subst q
  have := nn (show 0≤10-p by grind) e0
  have := nn (show 0≤h by grind) (show 0≤1/64-h by grind)
  have a10 : 10≤p+w := by
    by_cases l : p+w≤9
    · have := nn (show 0≤9-p-w by grind) (show 0≤1-h by grind);unfold slip at s;grind
    grind
  have := nn (show 0≤p+w-10 by grind) (show 0≤1-h by grind)
  have := nn s (show 0≤h by grind)
  unfold slip at *;grind
end E612.Six
