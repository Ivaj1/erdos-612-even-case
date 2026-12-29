import InletBase
namespace E612.Inlet
open Endpoint Harbor
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R i j k T p q w A D : Int}

theorem angle (a : Window T r L x y z R i j k) (e X Y Z g h B v : Rat)
    (he : 0<e) (hr : (r:Rat)*e=1) (xe : (x:Rat)*e=X) (ye : (y:Rat)*e=Y) (ze : (z:Rat)*e=Z)
    (pg : (i:Rat)*g=i-X) (qh : Y=(j:Rat)*(1+h)) (wB : (k:Rat)*B=k-Z)
    (vd : v=Y-3*(T:Rat)/2+T*e/2) :
    4/den T*((y:Rat)-(3*(T:Rat)*r-T)/2-1)-4*Z≤2*price i j k X g h B v e := by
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
  obtain ⟨s,n,v1,est⟩ := estimate (by grind) (by grind) e0 pg qh (by grind) wB hh hg hb
    (by grind) (show 0≤v by grind) vd rfl

  have j6 : 6≤(j:Rat) := Rat.intCast_le_intCast.mpr (enough a).1
  have ja := Rat.intCast_le_intCast.mpr (show 2*y≤3*T*r-T+2*i by omega)
  have := nn (Rat.le_of_lt (pos a.hw)) (show 0≤B-h by grind)
  exact mix (selection a.ht).1 e0 (by grind) j6 (by grind) (by grind) (by grind)
    qh (by grind) (by have := sc a.hz;grind) (by grind) hh' est

def reach (T r A D : Int) : Rat :=
  (3*(T:Rat)*r-T)/2-A-D-den T*X r D

def directed (T r A D : Int) : Rat :=
  ((r:Rat)-1)/den T*max 0 (reach T r A D)

theorem clean {e K J Y Z V0 : Rat} (pe : 0<e) (hr : (r:Rat)*e=1) (pk : 0<K)
    (z0 : 0≤J)
    (a : 4/K*(Y-1)-4*Z≤2*J) (b : V0≤Y-1-K*Z) :
    2*(1+e)*e*(((r:Rat)-1)/K*max 0 V0)≤J := by
  have := Rat.div_mul_cancel (a:=4) (b:=K) (by grind)
  have f := Rat.div_mul_cancel (a:=((r:Rat)-1)) (b:=K) (by grind)
  have u := congrArg (fun i => i*(Y-1)) this
  have := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt pk)
  have u' : V0≤K*J/2 := by grind
  by_cases l : V0≤0
  · simp only [Rat.max_def];grind
  have := nn (sq e) (show 0≤V0 by grind)
  have := congrArg (fun i => i*V0) hr
  have := congrArg (fun i => i*e*V0) hr
  have := congrArg (fun i => i*e*V0) f
  have := congrArg (fun i => i*e*e*V0) f
  apply Rat.le_of_mul_le_mul_left _ pk
  simp only [Rat.max_def];grind

theorem fund (a : Window T r L x y z R p q w) :
    rate r*directed T r R z≤single T r x y z p q w := by
  let e := eps r
  let v := X r y-3*(T:Rat)/2+T*e/2
  obtain ⟨he,hr,_⟩ := scaling a.hr
  have i := gap r x a.hp
  have j := gap r y a.hq
  have u := gap r z a.hw
  have j' : X r y=(q:Rat)*(1+ -g r y q) := by grind
  have k := normalized a e (X r x) (X r y) (X r z) (g r x p) (-g r y q) (g r z w)
    v he hr rfl rfl rfl i j' u rfl

  have b := angle a e (X r x) (X r y) (X r z) (g r x p) (-g r y q) (g r z w)
    v he hr rfl rfl rfl i j' u rfl
  have eq : single T r x y z p q w=Endpoint.price p q w (X r x) (g r x p)
      (-g r y q) (g r z w) v e := by
    rw [← Endpoint.identity p q w (X r x) (X r z) (g r x p) (-g r y q)
      (g r z w) v e (by grind)]
    unfold single edge half U v e
    grind
  have := Rat.intCast_le_intCast.mpr (show 3*T*r-T+1≤R+y+z by have :=a.triple;have :=a.right;have :=a.hw;omega)
  have h := clean (V0:=reach T r R z) he hr (selection a.ht).2 k.1 b (by unfold reach;grind)
  rw [eq];unfold rate directed;grind
end E612.Inlet
