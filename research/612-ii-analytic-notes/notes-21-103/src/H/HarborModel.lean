import HarborHigh
namespace E612.Harbor
open Endpoint
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
set_option linter.unusedVariables false
variable {p q w X Y Z g h B v e J t C : Rat}
variable {r L x y z R i j k T A D : Int}
def tier (T : Int) := (T=7 ∨ T=8 ∨ T=9)
def cut (T : Int) : Rat := if T=7 then 10 else 3*(T:Rat)/2

theorem selectTier (a : tier T) : Types T (cut T) := by
  rcases a with rfl|rfl|rfl <;> unfold Types cut <;> grind

theorem payment (a : tier T) (hp : 1≤p) (hw : 1≤w) (hq : 6≤j)
    (he : 0≤e) (ee : 16*e≤1)
    (pv : w*e≤v) (pv2 : 3*e≤2*v) (vp : v≤p*e)
    (h1 : Y=(j:Rat)*(1+h)) (h2 : h≤1) (vy : v=Y-3*(T:Rat)/2+T*e/2)
    (sum : 3*(T:Rat)+1≤p+j+w)
    (e1 : (3*(j:Rat)+4*w)*h*h-4*(v-w*e)*h≤2*J)
    (e2 : p*h*h+(1+h)*slip T p j w h e+(3*(j:Rat)+4*w)*h*h-4*(v-w*e)*h≤2*J) :
    Lower T (cut T) p j w J := by
  have ht := selectTier a
  have j6 : 6≤(j:Rat) := Rat.intCast_le_intCast.mpr hq
  have hs (u : 2*j≤3*T-1) : 2*(j:Rat)≤3*T-1 := by have := Rat.intCast_le_intCast.mpr u;grind
  by_cases neg : h≤0
  · have z : 3*T≤2*j := by
      by_cases y0 : 2*j<3*T
      · have := hs (by omega)
        have := nn (show 0≤(j:Rat) by grind) (show 0≤ -h by grind)
        have : (T:Rat)≤9 := by unfold Types at ht;grind
        have := nn (show 0≤9-(T:Rat) by grind) he;grind
      omega
    have hq0 := Rat.intCast_le_intCast.mpr z
    exact down hp hw j6 he ee pv neg (by grind) ht sum e1 e2
  have pos : 0≤h := by grind
  have pay := positive hw he pos h1 vy e2
  by_cases small : 2*j<3*T
  · exact lowerSide hq rfl he ee pv2 h2 (hs (by omega)) pos h1 vy ht sum pay
  by_cases big : 3*T<2*j
  · have := Rat.intCast_le_intCast.mpr (show 3*T+1≤2*j by omega)
    exact upper hp hw j6 he ee vp (by grind) pos h1 vy ht sum pay
  unfold tier at a
  have j0 : j=12 := by omega
  have t0 : T=8 := by omega
  subst j T
  have v0 := tie (p:=p) (w:=w) (J:=J) he ee pos (by grind) (by grind)
  unfold Lower cut at *;grind

def lit (T r x y : Int) : Prop := 2*(x+y)<3*T*r-T

structure Window (T r L x y z R i j k : Int) : Prop where
  ht : tier T
  hr : 16≤r
  hL : 1≤L
  hR : 1≤R
  hx : 1≤x
  hy : 1≤y
  hz : 1≤z
  hp : 1≤i
  hq : 1≤j
  hw : 1≤k
  triple : x+y+z=3*T*r-T+j
  left : L+j=z+i
  right : R+j=x+k
  first : j*x+i*y≤2*r*i*j
  last : j*z+k*y≤2*r*j*k
  mark : lit T r R z
  stop : ¬lit T r x L

theorem enough (a : Window T r L x y z R i j k) : 6≤j ∧ 3*T+1≤i+j+k := by
  have hr := a.hr;have hp := a.hp;have hw := a.hw;have hq := a.hq
  have ht := a.triple;have hx := a.hx;have f := a.first;have g := a.last
  have l := a.left;have h := a.right;have m := a.mark;have b := a.stop
  have g0 := a.ht
  unfold lit at m b;unfold tier at g0
  have u : 0≤2*r*j-y := by
    by_cases c : 2*r*j<y
    · have := Int.mul_pos hp (show 0<y-2*r*j by omega)
      have := Int.mul_pos hq hx;grind
    omega
  have v : 6≤j := by
    by_cases c : j≤5
    · have := Int.mul_le_mul_of_nonneg_left c (show 0≤2*r by omega)
      rcases g0 with rfl|rfl|rfl <;> omega
    omega
  refine ⟨v,?_⟩
  by_cases d : i+j+k≤3*T
  · have e0 : j*(x+z)≤(3*T-j)*(2*r*j-y) := by
      have := Int.mul_nonneg (show 0≤3*T-j-i-k by omega) u;grind
    rcases g0 with rfl|rfl|rfl <;>
      rcases (show j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 by omega)
        with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  omega
end E612.Harbor
