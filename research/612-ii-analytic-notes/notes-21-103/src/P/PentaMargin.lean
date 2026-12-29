import PentaPrice
namespace E612.Penta
open Endpoint
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {p q w X Y Z g h B v e J : Rat}

theorem lowSide (hp : 1≤p) (hw : 1≤w) (he : 0≤e) (ee : 9*e≤1)
    (h1 : Y=q*(1+h)) (hq : 1≤q) (z : 0≤h) (h2 : h≤1)
    (b : X+Y≤15+(q-6)*e) (vy : v=Y-15/2+5*e/2) (pv : w*e≤v) (vp : v≤p*e)
    (sl : 0≤slip p q w h e)
    (j0 : middle q w h v e≤J)
    (j1 : 3*p/8-X/2+middle q w h v e≤J)
    (j2 : p*h*h/2+(1+h)*slip p q w h e/2+middle q w h v e≤J)
    (pi : p≤7 ∨ 8≤p) (qi : q≤5 ∨ q=6 ∨ q=7) :
    0≤J ∧ (p-7)/4≤J := by
  have := nn (show 0≤w-1 by grind) he
  have := nn (show 0≤2*w-2 by grind) (sq h)
  have := nn (show 0≤w-1 by grind) (nn (show 0≤1-h by grind) (show 0≤1+h by grind))
  have := nn (show 0≤h by grind) (show 0≤1-h by grind)
  have := nn (show 0≤p-1 by grind) (sq h)
  have := nn sl z
  have := sq h
  unfold middle at *
  rcases qi with u|u|u
  · have := nn (show 0≤5-q by grind) z
    have := nn (show 0≤5-q by grind) he
    have := nn (show 0≤5-q by grind) (sq h)
    have := nn (show 0≤q*h-7/3-v+w*e by grind) z
    grind
  · subst q
    have := nn (show 0≤6*h-4/3-v+w*e by grind) z
    have := nn (show 0≤h-2/9 by grind) z
    have := nn (show 0≤1/9-e by grind) z
    unfold slip at *;grind
  subst q
  have := nn (show 0≤7*h-1/3-v+w*e by grind) z
  have := nn (show 0≤1/9-e by grind) z
  rcases pi with a|a
  · have := nn (show 0≤7-p by grind) he
    have := nn (show 0≤2/3-h by grind) z
    grind
  unfold slip at *
  grind

theorem bound (hp : 1≤p) (hq : 1≤q) (hw : 1≤w)
    (he : 0<e) (ee : 9*e≤1)
    (g1 : p*g=p-X) (h1 : Y=q*(1+h)) (x0 : 0≤X)
    (h0 : -1≤h) (h2 : h≤1) (hg : h≤g) (hb : h≤B)
    (b : X+Y≤15+(q-6)*e) (vy : v=Y-15/2+5*e/2) (pv : w*e≤v) (vp : v≤p*e)
    (tr : X+Y+w*(1-B)=15+(q-5)*e)
    (pi : p≤7 ∨ 8≤p) (qi : q≤5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ 9≤q) (wi : p+w≤7 ∨ 8≤p+w) :
    0≤price p q w X g h B v e ∧ (p-7)/4≤price p q w X g h B v e := by
  have e0 := Rat.le_of_lt he
  have t := nn (show 0≤w by grind) e0
  obtain ⟨s,a,c,d,j⟩ := splitCost hp hw e0 g1 h1 x0 h0 hg hb tr (show 0≤v by grind)
  by_cases z : h≤0
  · exact nonposSide hp hw e0 ee h1 hq h0 z x0 b vy pv a c j pi (by grind)
  by_cases l : 8≤q
  · exact highSide hp hw e0 ee h1 l (by grind) h2 b vy vp s a c j pi (by grind) wi
  exact lowSide hp hw e0 ee h1 hq (by grind) h2 b vy pv vp s a d j pi (by grind)

theorem splitInt (n m : Int) : (n:Rat)≤m ∨ (m:Rat)+1≤n := by
  rcases (show n≤m ∨ m+1≤n by omega) with h|h
  · exact Or.inl (Rat.intCast_le_intCast.mpr h)
  have := Rat.intCast_le_intCast.mpr h
  grind
end E612.Penta
