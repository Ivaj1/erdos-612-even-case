import BeamFour
namespace E612.Beam
open Endpoint Harbor Bridge
set_option maxHeartbeats 12000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}
variable {P Q W Y Z e t J T D V m G F : Rat}


def tunnel (r A B : Int) :=
  min (14*r-48-A-B) (min (27*r-54-2*A-B) ((27*r-82-A-2*B)/2))

def bonus (r A B : Int) : Rat := ((r:Rat)-1)/2*tunnel r A B

theorem reachGate (a : Arrival r L x y z R p q w) :
    tunnel r R z ≤ p+2*q+2*w-57 := by
  have :=(size a).1;have :=a.hw;have :=a.l;have :=a.b
  have h:=a.out;unfold sector at h
  unfold tunnel;omega

theorem clamp (a : Arrival r L x y z R p q w) :
    half 9 r x p L≤(p:Rat)+1+(2*(p:Rat)-9-2*w)*eps r := by
  obtain ⟨he,hr,_⟩:=scaling a.hr
  have sc {u v : Int} (t : u≤v) : (u:Rat)*eps r≤(v:Rat)*eps r :=
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr t) (Rat.le_of_lt he)
  have f:=a.first;have l:=a.l;have m:=a.tr;have y1:=a.hy;have hL:=a.hL
  have out:=a.out;unfold sector at out;have :=a.hx;have :=a.hr
  have :=(height a).1
  have t:=sc (by omega : 27*r-9≤2*(x+L))
  have b:=sc (by omega : 2*(x+L)≤28*r-18+2*p-2*w)
  have u := gap r x a.hp
  have z0 := sc (by have :=a.hx;omega : 0≤x)
  have s : x≤2*r*p := by
    apply Int.le_of_mul_le_mul_left _ a.hq
    have :=Int.mul_nonneg (Int.le_of_lt a.hp) (Int.le_of_lt y1);grind
  have :=sc s
  have :=congrArg (fun d => 2*d*(p:Rat)) hr
  have a0 : -1≤g r x p ∧ g r x p≤1 := by
    constructor
    all_goals apply Rat.le_of_mul_le_mul_left _ (pos a.hp);unfold X at u;grind
  have g2:=nn (by grind : 0≤1-g r x p) (by grind : 0≤1+g r x p)
  have :=nn (show 0≤(p:Rat) by have :=pos a.hp;grind) g2
  have :=nn (show 0≤2*(X r x+X r L)-27+9*eps r by unfold X;grind) (by grind : 0≤1-g r x p)
  unfold half X at *;grind

theorem bonusRaw (he : 0≤e) (h : 16*e≤1) (p1 : 1≤P) (w1 : 1≤W) :
    (1-e*e)*(P+2*Q+2*W-57)+(P+1+(2*P-9-2*W)*e)
     ≤2*(1+e)*(P+Q+W-27+(9-Q)*e) := by
  have :=nn (by grind : 0≤1-16*e) he
  have :=nn (by grind : 0≤W-1) he
  have :=nn (by grind : 0≤P+2*W-3) (sq e)
  grind

theorem available (a : Arrival r L x y z R p q w) :
    rate r*bonus r R z≤part 1 9 r x y z p q w := by
  obtain ⟨he,hr,ra⟩:=scaling a.hr
  have v:=Rat.intCast_le_intCast.mpr a.hr
  have t:=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (reachGate a))
    (show 0≤((r:Rat)-1)/2 by grind)
  have :=Rat.mul_le_mul_of_nonneg_left t ra
  have :=nn (show 0≤(r:Rat)-16 by grind) (Rat.le_of_lt he)
  have u:=bonusRaw (Q:=(q:Rat)) (Rat.le_of_lt he) (by grind)
    (show 1≤(p:Rat) by have :=Rat.intCast_le_intCast.mpr a.hp;grind)
    (show 1≤(w:Rat) by have :=Rat.intCast_le_intCast.mpr a.hw;grind)
  have k : rate r*((r:Rat)-1)/2=1-eps r*eps r := by
    have :=congrArg (fun d => d*eps r) hr
    unfold rate;grind
  have b :=congrArg (fun t => t*((p:Rat)+2*q+2*w-57)) k
  have c : rate r*(cost 9 r p q w:Rat)=2*(1+eps r)*((p:Rat)+q+w-27+(9-q)*eps r) := by
    have :=congrArg (fun d => 2*(1+eps r)*d*((p:Rat)+q+w-27)) hr
    unfold rate cost;grind
  rw [identity a,c]
  have :=clamp a
  unfold bonus
  grind
end E612.Beam
