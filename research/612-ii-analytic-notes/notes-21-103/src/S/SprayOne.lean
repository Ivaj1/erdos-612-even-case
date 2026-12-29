import SprayBase
namespace E612.Spray
open Endpoint Harbor Inlet
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R i j k T p q w A D : Int}

theorem width (a : Window T r L x y z R i j k) (e X Y Z g h B v : Rat)
    (he : 0<e) (hr : (r:Rat)*e=1) (xe : (x:Rat)*e=X) (ye : (y:Rat)*e=Y) (ze : (z:Rat)*e=Z)
    (pg : (i:Rat)*g=i-X) (qh : Y=(j:Rat)*(1+h)) (wB : (k:Rat)*B=k-Z)
    (vd : v=Y-3*(T:Rat)/2+T*e/2) :
    (i:Rat)+4+4*e-3/5*(3*(T:Rat)-T*e)-(6+4*e)*Z≤2*price i j k X g h B v e := by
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

  have t7 : 7≤(T:Rat) := by
    rcases a.ht with h|h|h <;> rw [h] <;> decide +kernel
  have : 0≤v := by grind
  have yz := sc (show y≤3*T*r-T+(k-1) by have := a.hR;have := a.hz;omega)
  exact sharp t7 e0 (by grind) (pos a.hq) (by grind) qh
    (by grind) (by grind) hh' (by have := sc a.hz; grind) est

def level (T r A B : Int) : Rat := (3*(T:Rat)*r-T)/2-A-B+5+4*eps r-3/5*(3*(T:Rat)-T*eps r)-(6+4*eps r)*X r B

def supply (T r A B : Int) := ((r:Rat)-1)/4*max 0 (level T r A B)

theorem liquid (a : Window T r L x y z R p q w) :
    rate r*supply T r R z≤single T r x y z p q w := by
  let e := eps r
  let v := X r y-3*(T:Rat)/2+T*e/2
  obtain ⟨he,hr,_⟩ := scaling a.hr
  have i := gap r x a.hp
  have j := gap r y a.hq
  have u := gap r z a.hw
  have j' : X r y=(q:Rat)*(1+ -g r y q) := by grind
  have k := normalized a e (X r x) (X r y) (X r z) (g r x p) (-g r y q) (g r z w)
    v he hr rfl rfl rfl i j' u rfl

  have b := width a e (X r x) (X r y) (X r z) (g r x p) (-g r y q) (g r z w)
    v he hr rfl rfl rfl i j' u rfl
  have eq : single T r x y z p q w=Endpoint.price p q w (X r x) (g r x p)
      (-g r y q) (g r z w) v e := by
    rw [← Endpoint.identity p q w (X r x) (X r z) (g r x p) (-g r y q)
      (g r z w) v e (by grind)]
    unfold single edge half U v e
    grind
  have := Rat.intCast_le_intCast.mpr (show 3*T*r-T+1≤R+y+z by have :=a.triple;have :=a.right;have :=a.hw;omega)

  have l := Rat.intCast_le_intCast.mpr (show 3*T*r-T+2≤2*R+2*z+2*p by
    have :=a.right;have :=a.left;have :=a.triple;have :=a.hw;have :=a.stop;unfold lit at this;omega)
  have m : (4:Rat)/4*(((p:Rat)+4+4*eps r-3/5*(3*(T:Rat)-T*eps r)-(6+4*eps r)*X r z+1)-1)-4*(0:Rat) ≤
       2*Endpoint.price p q w (X r x) (g r x p) (-g r y q) (g r z w) v e := by unfold e at *;grind
  have := Rat.intCast_le_intCast.mpr a.hw
  have h := clean (K:=4) (Z:=0) (Y:=(p:Rat)+4+4*eps r-3/5*(3*(T:Rat)-T*eps r)-(6+4*eps r)*X r z+1) (V0:=level T r R z) he hr (by decide +kernel) k.1 m (by unfold level;grind)
  rw [eq];unfold rate supply;grind

end E612.Spray
