import BeamCorner
namespace E612.Beam
open Endpoint Harbor Bridge
set_option maxHeartbeats 11500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}
variable {P Q W X Y Z e t J T D U V m : Rat}

structure Arrival (r L x y z R p q w : Int) : Prop where
  hr : 16≤r
  hL : 1≤L
  hR : 1≤R
  hx : 1≤x
  hy : 1≤y
  hz : 1≤z
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  tr : x+y+z=27*r-9+q
  l : L+q=z+p
  b : R+q=x+w
  first : q*x+p*y≤2*r*p*q
  last : q*z+w*y≤2*r*q*w
  hs : sector r R z
  out : ¬sector r x L

theorem height (a : Arrival r L x y z R p q w) :
    13*r+w≤y ∧ 2*y≤27*r-9+2*p ∧ 27*r-9+2*w-z≤2*y := by
  have := a.hr;have := a.hL;have := a.hx;have := a.tr;have := a.l;have := a.b
  have m := a.hs; have o := a.out
  unfold sector at m o;omega

theorem size (a : Arrival r L x y z R p q w) :
    7≤q ∧ 28≤p+q+w ∧ (p+q+w=28 → 12≤q) ∧ (q=12 → z≤r ∨ 2≤w) := by
  have hr := a.hr;have t:=a.tr
  have hx := a.hx;have hz:=a.hz
  have hp := a.hp;have hq:=a.hq;have hw:=a.hw
  have j := a.first;have k:=a.last
  have hh := height a
  have lo := Link.low hr hx hz t hp hq hw (by omega) j k
  refine ⟨lo.1,?_,by omega,?_⟩
  · by_cases u : p+q+w≤27
    · have q14 : 14≤q := by omega
      have e : 0≤2*r*q-y := by
        have := Int.mul_le_mul_of_nonneg_left q14 (show 0≤2*r by omega);omega
      have := Int.mul_nonneg (show 0≤27-q-p-w by omega) e
      have v : y≤q*r := by
        have := Int.mul_le_mul_of_nonneg_right q14 (show 0≤r by omega);omega
      have := Int.mul_nonneg (show 0≤2*q-27 by omega) (show 0≤q*r-y by omega)
      have := Int.mul_pos (show 0<q-9 by omega) (show 0<q by omega)
      have := congrArg (fun h => q*h) t
      grind
    omega
  intro q12
  by_cases l : 2≤w
  · exact Or.inr l
  have w1 : w=1 := by omega
  rw [w1,q12] at k;omega

end E612.Beam
