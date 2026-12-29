import DockShape
namespace E612.Dock
open Endpoint
set_option maxHeartbeats 3100000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem normalized (a : Window r L x y z R p q w) (e X Y Z g h B v : Rat)
    (he : 0<e) (hr : (r:Rat)*e=1) (xe : (x:Rat)*e=X) (ye : (y:Rat)*e=Y) (ze : (z:Rat)*e=Z)
    (pg : (p:Rat)*g=p-X) (qh : Y=(q:Rat)*(1+h)) (wB : (w:Rat)*B=w-Z)
    (vd : v=Y-9+3*e) :
    0≤price p q w X g h B v e ∧ 2*(1+e)*(cap r*e-ax r*(18-6*e+(w:Rat)*e-Y-Z)-byy r*Z)≤price p q w X g h B v e := by
  have sc {i j : Int} (t : i≤j) : (i:Rat)*e≤(j:Rat)*e :=
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr t) (Rat.le_of_lt he)
  have e0 := Rat.le_of_lt he
  have h0 := Rat.intCast_le_intCast.mpr a.hp
  have h1 := Rat.intCast_le_intCast.mpr a.hq
  have h2 := Rat.intCast_le_intCast.mpr a.hw
  have e4 := sc a.hr.1
  have hg := scaledPair r x y p q e X Y g h (pos a.hp) (pos a.hq) e0 hr xe ye pg qh
    (by have := Rat.intCast_le_intCast.mpr a.first; grind)
  have hb := scaledPair r z y w q e Z Y B h (pos a.hw) (pos a.hq) e0 hr ze ye wB qh
    (by have := Rat.intCast_le_intCast.mpr a.last; grind)
  have x0 := sc a.hx
  have y0 := sc a.hy
  have ht := a.triple; have hx := a.hx;have hz := a.hz
  have o := a.mark; have i := a.stop;unfold lit at o i
  have l := a.left; have f := a.right
  have j := sc (show x+y≤18*r+q-7 by omega)
  have k := sc (show y≤18*r+q-8 by omega)
  have b := sc (show 2*w+18*r≤2*y+6 by omega)
  have u := sc (show 2*y+6≤18*r+2*p by omega)

  have z0 := sc a.hz
  have vz := Rat.intCast_le_intCast.mpr (enough a).2
  have vq := Rat.intCast_le_intCast.mpr (enough a).1
  have hh : -1≤h := Rat.le_of_mul_le_mul_left (c:=(q:Rat)) (by grind) (pos a.hq)
  have hh' : h≤1 := Rat.le_trans hg (Rat.le_of_mul_le_mul_left (c:=(p:Rat)) (by grind) (pos a.hp))
  have := nn (Rat.le_of_lt (pos a.hw)) (show 0≤B-h by grind)
  have := nn (Rat.le_of_lt (pos a.hw)) e0
  have t := congrArg (fun i : Int => (i:Rat)*e) ht
  obtain ⟨s,n,m,key⟩ := estimate (by grind) (by grind) e0 pg qh (by grind) wB hh hg hb
    (by grind) (show 0≤v by grind) vd rfl
  obtain ⟨u0,u1,v0,v1⟩ := settings a.hr hr
  constructor
  · refine free (by grind) (by grind) (by grind) e0 (by grind) qh hh'
      (by grind) (by grind) vd (by grind) ?_ s n m
    rcases (show q≤8 ∨ q=9 ∨ 10≤q by omega) with c|rfl|c
    · have := Rat.intCast_le_intCast.mpr c;grind
    · grind
    have := Rat.intCast_le_intCast.mpr c;grind
  exact mix he (by grind) (by grind) qh (by grind) (by grind) key
    u0 rfl u1 (by grind) (by grind) hh' v0 v1
end E612.Dock
