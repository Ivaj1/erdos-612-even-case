import TriPrice
namespace E612.TriCase
open Endpoint
set_option maxHeartbeats 3100000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem normalized (a : Window r L x y z R p q w) (e X Y Z g h B v : Rat)
    (he : 0<e) (hr : (r:Rat)*e=1) (xe : (x:Rat)*e=X) (ye : (y:Rat)*e=Y) (ze : (z:Rat)*e=Z)
    (pg : (p:Rat)*g=p-X) (qh : Y=(q:Rat)*(1+h)) (wB : (w:Rat)*B=w-Z)
    (vd : v=Y-15/2+5*e/2) :
    0≤price p q w X g h B v e ∧
    (1+e)*e/48*(200-4*(R:Rat)-48*(z:Rat))≤price p q w X g h B v e := by
  have sc {i j : Int} (t : i≤j) : (i:Rat)*e≤(j:Rat)*e :=
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr t) (Rat.le_of_lt he)
  have e0 := Rat.le_of_lt he
  have h0 := Rat.intCast_le_intCast.mpr a.hp
  have h1 := Rat.intCast_le_intCast.mpr a.hq
  have h2 := Rat.intCast_le_intCast.mpr a.hw
  have e4 := sc a.hr
  have hg := scaledPair r x y p q e X Y g h (pos a.hp) (pos a.hq) e0 hr xe ye pg qh
    (by have := Rat.intCast_le_intCast.mpr a.first; grind)
  have hb := scaledPair r z y w q e Z Y B h (pos a.hw) (pos a.hq) e0 hr ze ye wB qh
    (by have := Rat.intCast_le_intCast.mpr a.last; grind)
  have x0 := sc a.hx
  have y0 := sc a.hy
  have ht := a.triple; have hx := a.hx;have hz := a.hz
  have o := a.mark; have i := a.stop;unfold lit at o i
  have l := a.left; have f := a.right
  have j := sc (show x+y≤15*r+q-6 by omega)
  have k := sc (show y≤15*r+q-7 by omega)
  have b := sc (show 2*w+15*r≤2*y+5 by omega)
  have u := sc (show 2*y+5≤15*r+2*p by omega)

  have z0 := sc a.hz
  have vz := Rat.intCast_le_intCast.mpr (enough a).2
  have vq := Rat.intCast_le_intCast.mpr (enough a).1
  have hh : -1≤h := Rat.le_of_mul_le_mul_left (c:=(q:Rat)) (by grind) (pos a.hq)
  have hh' : h≤1 := Rat.le_trans hg (Rat.le_of_mul_le_mul_left (c:=(p:Rat)) (by grind) (pos a.hp))
  have := nn (Rat.le_of_lt (pos a.hw)) (show 0≤B-h by grind)
  have := nn (Rat.le_of_lt (pos a.hw)) e0
  have t := congrArg (fun i : Int => (i:Rat)*e) ht
  obtain ⟨s,n,m,key⟩ := Mini.estimate (by grind) (by grind) e0 pg qh (by grind) wB hh hg hb
    (by grind) (show 0≤v by grind) vd rfl
  have hr3 : r=3 := by have := a.hr;have := a.ru;omega
  have ec : e=1/3 := by rw [hr3] at hr;grind
  constructor
  · refine free (by grind) (by grind) (by grind) ec qh hh hh' vd
      (by grind) (by grind) s n m (by grind) ?_ ?_ (by grind)
    · rcases (show q≤7 ∨ q=8 ∨ 9≤q by omega) with c|rfl|c
      · have := Rat.intCast_le_intCast.mpr c;grind
      · grind
      have := Rat.intCast_le_intCast.mpr c;grind
    intro g1 g2
    have := nn (show 0≤(q:Rat)-1 by grind) (Rat.le_of_lt g2)
    have t1 := Rat.intCast_le_intCast.mp (show ((8:Int):Rat)≤(q:Rat) by grind)
    have t2 : r*q<y := by
      by_cases k0 : y≤r*q
      · have k1 := sc k0
        have k2 := congrArg (fun v => v*(q:Rat)) hr
        grind
      omega
    have := Rat.intCast_le_intCast.mpr (kick a t1 t2)
    grind
  have j0 := Rat.intCast_le_intCast.mpr (outer a)
  have j1 := congrArg (fun i : Int => (i:Rat)) (show R=40+w-y-z by omega)
  exact ramp (by grind) ec ye ze qh (by grind) key (by grind)
end E612.TriCase
