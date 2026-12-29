import MesaEdge
namespace E612.Mesa
open Harbor Endpoint
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def enoughPay (p q : Int) (J : Rat) :=
  0≤J ∧ (p:Rat)-15≤5*J ∧ (p:Rat)+q-26≤8*J

theorem tangent (P G X b : Rat) (hp : 0≤P) (v : P*G=P-X) :
    (2*b-b*b)*P-2*b*X≤P*G*G := by
  have := nn hp (sq (G-b));have := congrArg (fun h => h*b) v;grind

theorem wideCharge {P Q H G X Y J e : Rat} (hp : 0≤P) (hq : 0≤Q)
    (pg : P*G=P-X) (qh : Q*H=Q-Y) (hx : X≤75/7+11*e+Q*e) (hy : Y≤21+Q*e)
    (total : X+Y≤21+Q*e) (ee : 65*e≤1)
    (b : P*G*G+Q*H*H≤2*J) :
    0≤J ∧ P-15≤5*J ∧ P+Q-26≤8*J := by
  have := nn hp (sq G);have := nn hq (sq H)
  have := nn hq (show 0≤1-65*e by grind)
  have := tangent P G X (3/10) hp pg
  have := tangent Q H Y (3/200) hq qh
  have := tangent P G X (3/20) hp pg
  have := tangent Q H Y (3/20) hq qh
  grind

structure Entry (r L x y z R p q w : Int) : Prop where
  hr : 65≤r
  hL : 1≤L
  hx : 1≤x
  hy : 1≤y
  hz : 1≤z
  hR : 1≤R
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  triple : x+y+z=21*r-7+q
  left : L+q=z+p
  right : R+q=x+w
  first : q*x+p*y≤2*r*p*q
  last : q*z+w*y≤2*r*q*w
  start : ¬Mesa.lit r x L
  finish : Mesa.lit r R z

theorem wideBill (a : Entry r L x y z R p q w) (hm : 21*r-7≤2*(R+z)) :
    enoughPay p q (single 7 r x y z p q w) := by
  have t:=a.triple;have d:=a.finish;unfold Mesa.lit at d
  have v:=a.right;have w0:=a.hw;have :=a.hz
  have hr:=a.hr;have :=a.hq;have :=a.hR
  have j := edgeReduce a.hr a.hq a.hw hm d.1 a.hR (by omega) a.last (by omega)
  have side : 21*r-7≤2*(x+y) := by omega
  have pg := gap r x a.hp
  have qh := gap r y a.hq
  obtain ⟨he,eq,_⟩:=scaling (show 16≤r by omega)
  have sc {i j : Int} (l : i≤j) : (i:Rat)*eps r≤(j:Rat)*eps r :=
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr l) (Rat.le_of_lt he)
  have bp := scaledPair r x y p q (eps r) (X r x) (X r y)
      (Harbor.g r x p) (-(Harbor.g r y q)) (pos a.hp) (pos a.hq) (Rat.le_of_lt he)
      eq rfl rfl pg (by grind) (by have := Rat.intCast_le_intCast.mpr a.first;grind)
  have hh : 0≤2*(X r x+X r y)-21+7*eps r := by have := sc side;unfold X;grind
  have := nn hh (show 0≤Harbor.g r x p+Harbor.g r y q by grind)
  have v1 : (p:Rat)*g r x p*g r x p+(q:Rat)*g r y q*g r y q ≤2*single 7 r x y z p q w := by
    unfold single edge half at *;grind
  have h0 := a.hx
  have := sc (show 7*x≤75*r+77+7*q by omega)
  have := sc (show x+y≤21*r+q by omega)
  have := sc (show y≤21*r+q by omega)
  have := sc hr
  unfold enoughPay
  exact wideCharge (e:=eps r) (Rat.le_of_lt (pos a.hp)) (Rat.le_of_lt (pos a.hq)) pg qh
    (by unfold X;grind) (by unfold X;grind) (by unfold X;grind) (by grind) v1
end E612.Mesa
