import ThreeTools
namespace E612.Penta
open Endpoint
set_option maxHeartbeats 4400000
set_option linter.unusedVariables false
variable {p q w X Y Z g h B v e : Rat}

theorem tangent (hp : 1≤p) (pg : p*g=p-X) :
    p/2-X≤p*g*g/2 := by
  have := nn (show 0≤p by grind) (sq (1-g))
  grind

def slip (p q w h e : Rat) := (p+w-q)*(1-h)+(2*q-15)-(q-5)*e
def middle (q w h v e : Rat) := (3*q/2+2*w)*h*h-2*(v-w*e)*h

theorem splitCost (hp : 1≤p) (hw : 1≤w) (he : 0≤e)
    (g1 : p*g=p-X) (h1 : Y=q*(1+h)) (x0 : 0≤X)
    (h0 : -1≤h) (hg : h≤g) (hb : h≤B)
    (tr : X+Y+w*(1-B)=15+(q-5)*e) (pv : 0≤v) :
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

variable {J : Rat}

theorem nonposSide (hp : 1≤p) (hw : 1≤w) (he : 0≤e) (ee : 9*e≤1)
    (h1 : Y=q*(1+h)) (hq : 1≤q) (h0 : -1≤h) (z : h≤0) (x0 : 0≤X)
    (b : X+Y≤15+(q-6)*e) (vy : v=Y-15/2+5*e/2) (pv : w*e≤v)
    (j0 : middle q w h v e≤J)
    (j1 : p/2-X*(1+h)/2+middle q w h v e≤J)
    (j2 : p*h*h/2+(1+h)*slip p q w h e/2+middle q w h v e≤J)
    (pi : p≤7 ∨ 8≤p) (qi : q≤7 ∨ 8≤q) :
    0≤J ∧ (p-7)/4≤J := by
  have wh := nn (show 0≤w-1 by grind) he
  have g0 := nn (show 0≤v-w*e by grind) (show 0≤-h by grind)
  have := nn (show 0≤w by grind) (sq h)
  have := nn (show 0≤q by grind) (sq h)
  have := nn (show 0≤q by grind) (show 0≤-h by grind)
  have l : 8≤q := by grind
  unfold middle at *
  by_cases e2 : -1/2≤h
  · have := nn (show 0≤q-8 by grind) (show 0≤1+h-e by grind)
    have := nn (show 0≤15/2-8*h-X by grind) (show 0≤1+h by grind)
    have := sq (h+1/32)
    rcases pi with t|t
    · grind
    have := nn (show 0≤p+w-9 by grind) (show 0≤1-h by grind)
    have u : p-7≤slip p q w h e := by
      have := nn (show 0≤p+w-8 by grind) (show 0≤-h by grind)
      unfold slip;grind
    have := nn (show 0≤slip p q w h e by grind) (show 0≤1/2+h by grind)
    have := nn (show 0≤p by grind) (sq h)
    grind
  have := nn (show 0≤q by grind) (show 0≤1+h by grind)
  have := nn (show 0≤q by grind) (show 0≤1-9*e by grind)
  have := nn (show 0≤q by grind) (nn (show 0≤-1/2-h by grind) (show 0≤1/2-h by grind))
  have := nn (show 0≤X by grind) (show 0≤-1/2-h by grind)
  grind

theorem highSide (hp : 1≤p) (hw : 1≤w) (he : 0≤e) (ee : 9*e≤1)
    (h1 : Y=q*(1+h)) (l : 8≤q) (z : 0≤h) (h2 : h≤1)
    (b : X+Y≤15+(q-6)*e) (vy : v=Y-15/2+5*e/2) (vp : v≤p*e)
    (sl : 0≤slip p q w h e)
    (j0 : middle q w h v e≤J)
    (j1 : p/2-X*(1+h)/2+middle q w h v e≤J)
    (j2 : p*h*h/2+(1+h)*slip p q w h e/2+middle q w h v e≤J)
    (pi : p≤7 ∨ 8≤p) (qi : q=8 ∨ 9≤q) (wi : p+w≤7 ∨ 8≤p+w) :
    0≤J ∧ (p-7)/4≤J := by
  have := nn (show 0≤w-1 by grind) he
  have := nn (show 0≤3*q+4*w-28 by grind) (sq h)
  have := nn (show 0≤q-8 by grind) (show 0≤1+h-e by grind)
  have := nn (show 0≤p*e-v+w*e-e by grind) z
  unfold middle at *
  rcases pi with t|t
  · have := nn (show 0≤7-p by grind) he
    have := nn (show 0≤6/9-p*e+e by grind) z
    have := nn (show 0≤p by grind) (sq h)
    rcases wi with g0|g0
    · have := nn (show 0≤q by grind) z
      have a : q=8 := by grind
      subst q
      have := nn (show 0≤7-p-w by grind) (show 0≤1-h by grind)
      have h3 : 3*e≤h := by unfold slip at sl;grind
      have := nn (show 0≤7-p by grind) he
      have := nn (show 0≤6*e-p*e+e by grind) z
      have := nn (show 0≤h-3*e by grind) z
      grind
    have := nn (show 0≤p+w-8 by grind) (show 0≤1-h by grind)
    have d : 2/3≤slip p q w h e := by unfold slip;grind
    have := nn sl z
    have := sq (h-1/21)
    grind
  have := nn (show 0≤65/9-8*h-X by grind) (show 0≤1+h by grind)
  have := nn (show 0≤p-8 by grind) (show 0≤1-9*e by grind)
  have := nn (show 0≤p-8 by grind) (show 0≤1-h by grind)
  have := nn (show 0≤(p-1)/9-p*e+e by grind) z
  have := sq (h-1/24)
  grind
end E612.Penta
