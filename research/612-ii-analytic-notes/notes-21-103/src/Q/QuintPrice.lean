import ThreeTools
namespace E612.Quint
open Endpoint
set_option maxHeartbeats 4400000
set_option linter.unusedVariables false
variable {p q w X Y Z g h B v e : Rat}

theorem tangent (hp : 1≤p) (pg : p*g=p-X) :
    p/2-X≤p*g*g/2 := by
  have := nn (show 0≤p by grind) (sq (1-g))
  grind

theorem bound (hp : 1≤p) (hq : 1≤q) (hw : 1≤w)
    (he : 0<e) (ee : 27*e≤1)
    (g1 : p*g=p-X) (h1 : Y=q*(1+h)) (x0 : 0≤X)
    (h0 : -1≤h) (h2 : h≤1) (hg : h≤g) (hb : h≤B)
    (b : X+Y≤15+(q-6)*e) (vy : v=Y-15/2+5*e/2) (pv : w*e≤v) (vp : v≤p*e)
    (ints : q≤6 ∨ q=7 ∨ 8≤q) :
    0≤price p q w X g h B v e ∧ (11≤p → (p-11)/4≤price p q w X g h B v e) := by
  have e0 := Rat.le_of_lt he
  have t := tail w h B e hw e0 h0 hb
  have j : 0≤v := by have := nn (show 0≤w by grind) e0;grind
  have c := cross X v g h (by grind) hg
  have a := nn (show 0≤p by grind) (sq g)
  have d := nn (show 0≤3*q+4*w by grind) (sq h)
  have t0 := tangent hp g1
  by_cases z : h≤0
  · have g0 := nn (show 0≤v-w*e by grind) (show 0≤-h by grind)
    have e1 : p/2-4≤price p q w X g h B v e := by
      have := nn (show 0≤w by grind) (sq h)
      have g0a := nn x0 (show 0≤g-h by grind)
      have g0b := nn j (show 0≤g-h by grind)
      have gh := congrArg (fun l => l*g) g1
      by_cases e2 : -1/2≤h
      · have l : 8≤q := by
          have := nn (show 0≤q by grind) (show 0≤-h by grind);grind
        have := nn (show 0≤q-8 by grind) (show 0≤1+h-e by grind)
        have := nn (show 0≤71/10-8*h-X by grind) (show 0≤1+h by grind)
        have := sq (h+1/16)
        unfold price;grind
      have := nn (show 0≤q by grind) (show 0≤1+h by grind)
      have := nn (show 0≤q by grind) (show 0≤1-27*e by grind)
      have := nn (show 0≤q by grind) (nn (show 0≤-1/2-h by grind) (show 0≤1/2-h by grind))
      have := nn x0 (show 0≤-1/2-h by grind)
      unfold price;grind
    unfold price at *;grind
  have w0 := nn (show 0≤w-1 by grind) e0
  have p0 := nn (show 0≤p by grind) e0
  have q0 := nn (show 0≤q by grind) (show 0≤h by grind)
  have ph := nn (show 0≤p*e-v+w*e by grind) (show 0≤h by grind)
  have tg : 3*p/8-X/2≤p*g*g/2 := by
    have := nn (show 0≤p by grind) (sq (g-1/2));grind
  have six : q≤6 → 0≤(3*q/2+2*w)*h*h-2*(v-w*e)*h := by
    intro u
    have := nn (show 0≤2*w-q/2+1 by grind) (sq h)
    have := nn (show 0≤q*h-1-v+w*e by grind) (show 0≤h by grind)
    have := nn (show 0≤h by grind) (show 0≤1-h by grind)
    grind
  have g2 : 11≤p → (p-11)/4≤price p q w X g h B v e := by
    intro hp1
    by_cases u : q≤6
    · have := nn (show 0≤6-q by grind) e0
      have := six u
      unfold price;grind
    have := nn (show 0≤q-7 by grind) (show 0≤1+h-e by grind)
    have := nn (show 0≤p-11 by grind) (show 0≤1-27*e by grind)
    have := nn (show 0≤p*e-11*e by have := nn (show 0≤p-11 by grind) e0;grind) (show 0≤1-h by grind)
    have := nn (show 0≤1-27*e by grind) (show 0≤h by grind)
    unfold price;grind
  refine ⟨?_,g2⟩
  by_cases x : 11≤p
  · have := g2 x;grind
  have := nn (show 0≤11-p by grind) e0
  by_cases x0 : 4*e≤h
  · have := nn (show 0≤p by grind) (nn (show 0≤h by grind) (show 0≤h-4*e by grind))
    have := nn (show 0≤p by grind) (nn (show 0≤g-h by grind) (show 0≤g+h by grind))
    unfold price;grind
  rcases ints with hq6|h7|h8
  · have := six hq6
    unfold price;grind
  · have := nn (show 0≤2*w-2 by grind) (sq h)
    have := nn (show 0≤q*h-1/3-v+w*e by grind) (show 0≤h by grind)
    have := nn (show 0≤h by grind) (show 0≤1/4-h by grind)
    subst q;grind [price]
  grind
end E612.Quint
