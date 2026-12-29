import PilotRaw
namespace E612.Pilot
open Endpoint Harbor Inlet
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R i j k T p q w A D : Int}


def pivot (T r A B : Int) := (3*T*r-T+1)/2+1-A-B
def bestBill (T P : Int) (e U Z : Rat) : Rat :=
  let D:=3*(T:Rat)-T*e
  let K:=U*(D-3*Z)
  costQ T P K (optimum T P K)+4*(1+e)-2*D-(2+e)*U-4*e*Z
def level (T r A B : Int) :=
  bestBill T (pivot T r A B) (eps r) (X r (3*T*r-T+1-A-B)) (X r B)
def supply (T r A B : Int) := ((r:Rat)-1)/4*max 0 (level T r A B)

theorem applyBest {e V Z Y h J : Rat} (u : tier T) (P : Int)
    (h6 : 6≤j) (hw : 1≤k) (ee : 16*e≤1) (he : 0≤e)
    (vy : Y=V+e*(k-1)) (ub : 0≤V ∧ V≤27) (zb : 0≤Z ∧ Z≤27)
    (qh : Y=(j:Rat)*(1+h)) (pl : P≤i+k-1) (m : 3*T+1≤i+j+k)
    (est : (i:Rat)+j-3*T-(j-T)*e+(3*T-2*j-(j+T)*e)*h+4*k*(1+e)-(3+3*h+4*e)*Z≤2*J) :
    bestBill T P e V Z≤2*J := by
  have tb : 0≤3*(T:Rat)-T*e ∧ 3*(T:Rat)-T*e≤27 := by
    rcases u with rfl|rfl|rfl <;> grind
  have hh : V*(3*(T:Rat)-T*e-3*Z)≤729 := by
    have := nn ub.1 (show 0≤27-(3*(T:Rat)-T*e-3*Z) by grind);grind
  have t := best T P h6 hh
  have b := raw (J:=J) (p:=(i:Rat)) (P:=(P:Rat)) he ee (show 6≤(j:Rat) by have := Rat.intCast_le_intCast.mpr h6;grind)
      (show 1≤(k:Rat) by have := Rat.intCast_le_intCast.mpr hw;grind)
      qh vy zb.2 tb.1 (by have := Rat.intCast_le_intCast.mpr pl;grind)
      (by have := Rat.intCast_le_intCast.mpr m;grind) (by grind)
  unfold bestBill;dsimp only
  unfold costQ at *;grind

theorem wide (a : Window T r L x y z R i j k) (e X Y Z g h B v : Rat)
    (he : 0<e) (hr : (r:Rat)*e=1) (xe : (x:Rat)*e=X) (ye : (y:Rat)*e=Y) (ze : (z:Rat)*e=Z)
    (pg : (i:Rat)*g=i-X) (qh : Y=(j:Rat)*(1+h)) (wB : (k:Rat)*B=k-Z)
    (vd : v=Y-3*(T:Rat)/2+T*e/2) :
    bestBill T (pivot T r R z) e (((3*T*r-T+1-R-z:Int):Rat)*e) Z≤2*price i j k X g h B v e := by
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


  have t7 : 3*T*r≤27*r := by
    have :=a.hr;rcases a.ht with h|h|h <;> rw [h] <;> omega
  have tt : 7≤T := by rcases a.ht with h|h|h <;> omega
  have := a.hR;have :=a.hz;have :=a.hr
  have g0:=sc (show 0≤3*T*r-T+1-R-z by omega)
  have g1:=sc (show 3*T*r-T+1-R-z≤27*r by omega)
  have g2:=sc (show z≤27*r by omega)
  have := sc a.hz
  have := congrArg (fun n : Int => (n:Rat)*e) (show y=3*T*r-T+1-R-z+(k-1) by omega)
  exact applyBest (k:=k) (i:=i) (V:=(((3*T*r-T+1-R-z:Int):Rat)*e)) a.ht (pivot T r R z) (enough a).1 a.hw (by grind) e0 (by grind)
     (by grind) (by grind) qh (by unfold pivot;omega) (enough a).2 est

end E612.Pilot
