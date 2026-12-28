import Segmented
namespace E612.Spacing
open Seams Ledger Spine
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r L x y z p q v w : Int}
variable {a u : Ledger.Seq} {i j k n m : Nat}

open Endpoint Charges
set_option maxHeartbeats 7000000

def base (p q w g h X v : Rat) := p*g*g/2+(X+v)*(g-h)+3*q*h*h/2-
  2*(v+3/16)*h+2*(17/16)*(w-3/16)

theorem price (p q w g h X Y v : Rat) (hp : 1≤p) (hq : 8≤q) (hw : 1≤w)
    (hx : 0≤X) (hg : p*g=p-X) (hy : q*h=Y-q) (hh : h≤1) (hg' : h≤g)
    (cx : 16*X≤186+q) (cy : 16*Y≤234+w)
    (cv : v=Y-423/32) (ck : 232≤16*Y-w)
    (ca : 9≤X+v) (alt : 26≤p ∨ (p+q≥48 ∧ 23≤q)) :
    49/8 ≤ base p q w g h X v := by
  let T := 2*(v+3/16)-2*(w-1)/16
  have tr : 0≤T ∧ T≤53/16 := by unfold T;grind
  have bp := nn (show 0≤p by grind) (sq (2*g-1))
  have cp : 3*p/8-X/2≤p*g*g/2 := by grind
  have w1 := nn (show 0≤w-1 by grind) (show 0≤1-h by grind)
  have fee : p*g*g/2+(X+v)*(g-h)+3*q*h*h/2-T*h+221/128+2*(w-1) ≤ base p q w g h X v := by
    unfold base T;grind
  rcases alt with big|⟨joint,big⟩
  · have k : 26-X≤26*g := by
      have e : g≤1 := Rat.le_of_mul_le_mul_left (c:=p) (by grind) (by grind)
      have := nn (show 0≤p-26 by grind) (show 0≤1-g by grind)
      grind
    have z := nn (show 0≤X+v-9 by grind) (show 0≤g-h by grind)
    have qh := nn (show 0≤q by grind) (sq (3*h+1))
    have q1 := nn (show 0≤q-8 by grind) (sq h)
    have q2 := sq (112*h-5*(T+9))
    have q3 := nn (show 0≤53/16-T by grind) (show 0≤53/16+T+18 by grind)
    have e : -q*h/15-q/90-17/5≤3*q*h*h/2-(T+9)*h := by grind
    grind
  have z := nn (show 0≤X+v by grind) (show 0≤g-h by grind)
  have qh := nn (show 0≤q by grind) (sq (2*h+1))
  have q1 := nn (show 0≤q-23 by grind) (sq h)
  have q2 := sq (23*h-T)
  have q3 := nn (show 0≤53/16-T by grind) (show 0≤53/16+T by grind)
  have e : -q*h-q/4-1/4≤3*q*h*h/2-T*h := by grind
  grind

theorem strong (a : Window 16 L x y 3 z p q w) (hz : 186≤z ∧ z≤187) :
    Charges.rate 16 * 553 ≤ single 16 x y 3 p q w := by
  have a0 := a
  obtain ⟨_,hL,hR,hx,hy,_,hp,hq,hw,tr,l1,l2,xp,yp,_,stop⟩ := a
  have hqy := (caps a0).2.1
  have d : 8≤q := by omega
  have alt : 26≤p ∨ (48≤p+q ∧ 23≤q) := by omega
  let g := Charges.g 16 x p
  let h := -Charges.g 16 y q
  let X := Charges.X 16 x
  let Y := Charges.X 16 y
  have eg : (p:Rat)*g=p-X := gap _ _ hp
  have eh : (q:Rat)*h=Y-q := by have := gap 16 y hq;unfold h Y;grind
  have sl := scaledPair 16 x y p q (eps 16) X Y g h (pos hp) (pos hq)
    (by decide +kernel) (by decide +kernel) rfl rfl eg (by grind) (by have := Rat.intCast_le_intCast.mpr xp;grind)
  have e : eps 16=1/16 := by decide +kernel
  have pp : 1≤(p:Rat) := by have := Rat.intCast_le_intCast.mpr hp;grind
  have qq : 8≤(q:Rat) := by have := Rat.intCast_le_intCast.mpr d;grind
  have ww : 1≤(w:Rat) := by have := Rat.intCast_le_intCast.mpr hw;grind
  have t1 : 16*X=(x:Rat) := by unfold X Charges.X; rw [e]; grind
  have t2 : 16*Y=(y:Rat) := by unfold Y Charges.X; rw [e]; grind
  have zero : 0≤X := by have := Rat.intCast_le_intCast.mpr hx;grind
  have k1 : 16*X≤186+(q:Rat) := by have := Rat.intCast_le_intCast.mpr (show x≤186+q by omega);grind
  have k2 : 16*Y≤234+(w:Rat) := by have := Rat.intCast_le_intCast.mpr (show y≤234+w by omega);grind
  have k3 : 232≤16*Y-(w:Rat) := by have := Rat.intCast_le_intCast.mpr (show 232≤y-w by omega);grind
  have k4 : 9≤X+(Y-423/32) := by have := Rat.intCast_le_intCast.mpr (show 420≤x+y by omega);grind
  have alt' : 26≤(p:Rat) ∨ ((p:Rat)+q≥48 ∧ 23≤(q:Rat)) := by
    rcases alt with b|⟨c,d⟩
    · have := Rat.intCast_le_intCast.mpr b;grind
    have := Rat.intCast_le_intCast.mpr c;have := Rat.intCast_le_intCast.mpr d;grind
  have hh : h≤1 := by
    apply Rat.le_of_mul_le_mul_left _ (pos hq)
    have := Rat.intCast_le_intCast.mpr hqy;grind
  have low := price p q w g h X Y (Y-423/32) pp qq ww zero eg eh hh sl k1 k2 rfl k3 k4 alt'
  have eq : single 16 x y 3 p q w=base p q w g h X (Y-423/32) := by
    have := gap 16 3 hw
    unfold single edge half U base X Y g h
    simp only [Charges.X,e] at *
    grind
  have : Charges.rate 16*553≤49/8 := by decide +kernel
  rw [eq];grind
end E612.Spacing
