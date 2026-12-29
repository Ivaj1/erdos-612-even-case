import HarborModel
namespace E612.Harbor
open Endpoint
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
set_option linter.unusedVariables false
variable {p q w X Y Z g h B v e J t C : Rat}
variable {r L x y z R i j k T A D : Int}
theorem normalized (a : Window T r L x y z R i j k) (e X Y Z g h B v : Rat)
    (he : 0<e) (hr : (r:Rat)*e=1) (xe : (x:Rat)*e=X) (ye : (y:Rat)*e=Y) (ze : (z:Rat)*e=Z)
    (pg : (i:Rat)*g=i-X) (qh : Y=(j:Rat)*(1+h)) (wB : (k:Rat)*B=k-Z)
    (vd : v=Y-3*(T:Rat)/2+T*e/2) :
    Lower T (cut T) i j k (price i j k X g h B v e) := by
  have pos {n : Int} (n1 : 1≤n) : 0<(n:Rat) := by have := Rat.intCast_le_intCast.mpr n1;grind
  have sc {u v : Int} (t : u≤v) : (u:Rat)*e≤(v:Rat)*e :=
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr t) (Rat.le_of_lt he)
  have e0 := Rat.le_of_lt he
  have h0 := Rat.intCast_le_intCast.mpr a.hp
  have h2 := Rat.intCast_le_intCast.mpr a.hw
  have e4 := sc a.hr
  have hg := scaledPair r x y i j e X Y g h (pos a.hp) (pos a.hq) e0 hr xe ye pg qh
    (by have := Rat.intCast_le_intCast.mpr a.first; grind)
  have hb := scaledPair r z y k j e Z Y B h (pos a.hw) (pos a.hq) e0 hr ze ye wB qh
    (by have := Rat.intCast_le_intCast.mpr a.last; grind)
  have x0 := sc a.hx
  have y0 := sc a.hy
  have ht := a.triple;have hw := a.hw
  have o := a.mark; have m := a.stop;unfold lit at o m
  have l := a.left; have f := a.right
  have b := sc (show 2*k+3*T*r+1≤2*y+T by omega)
  have u := sc (show 2*y+T≤3*T*r+2*i by omega)
  have vz := Rat.intCast_le_intCast.mpr (enough a).2
  have hh : -1≤h := Rat.le_of_mul_le_mul_left (c:=(j:Rat)) (by grind) (pos a.hq)
  have hh' : h≤1 := Rat.le_trans hg (Rat.le_of_mul_le_mul_left (c:=(i:Rat)) (by grind) (pos a.hp))
  have := nn (show 0≤(k:Rat)-1 by grind) e0
  have := congrArg (fun n : Int => (n:Rat)*e) ht
  have := congrArg (fun n => n*(T:Rat)) hr
  obtain ⟨s,n,v1,_⟩ := estimate (by grind) (by grind) e0 pg qh (by grind) wB hh hg hb
    (by grind) (show 0≤v by grind) vd rfl
  exact payment a.ht (by grind) (by grind) (enough a).1 e0 (by grind)
    (by grind) (by grind) (by grind) qh hh' vd (by grind) n v1

def margin (T r A D : Int) : Rat :=
  (3*(T:Rat)*r-T)/2+2-cut T-A-D+max 0 ((D:Rat)/(r:Rat)-2)

def reserve (T r A D : Int) : Rat := ((r:Rat)-1)/10*max 0 (margin T r A D)

theorem reserveCost (a : Window T r L x y z R i j k) (v : Lower T (cut T) i j k J)
    (he : 0<e) (hr : (r:Rat)*e=1) :
    2*(1+e)*e*reserve T r R z≤J := by
  have h0 := Rat.intCast_le_intCast.mpr a.hw
  have rt := Rat.intCast_le_intCast.mpr a.hr
  have p : 0<(r:Rat) := by grind
  have bz : z≤2*r*k := by
    apply Int.le_of_mul_le_mul_left _ a.hq
    have := a.last;have := Int.mul_pos a.hw a.hy;grind
  have bz' : (z:Rat)/(r:Rat)≤2*k := by
    have := Rat.div_mul_cancel (a:=(z:Rat)) (b:=(r:Rat)) (by grind)
    have := Rat.intCast_le_intCast.mpr bz
    apply Rat.le_of_mul_le_mul_right _ p;grind
  have m := a.stop;unfold lit at m
  have l := a.left;have f := a.right
  have := Rat.intCast_le_intCast.mpr (show 3*T*r-T+2*k≤2*(R+z+i) by omega)
  obtain ⟨j0,j1⟩ := v
  have h : max 0 (margin T r R z)≤5*J := by
    unfold margin;simp only [Rat.max_def];grind
  let d := max 0 (margin T r R z)
  have dd : 0≤d := by unfold d;simp only [Rat.max_def];grind
  have := nn (sq e) dd
  have := congrArg (fun n => n*d) hr
  have := congrArg (fun n => n*d*e) hr
  change 2*(1+e)*e*(((r:Rat)-1)/10*d)≤J
  grind
end E612.Harbor
