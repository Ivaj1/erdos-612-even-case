import Crossing
namespace E612.Spacing
open Seams Ledger Spine
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r L x y z p q v w : Int}
variable {a u : Ledger.Seq} {i j k n m : Nat}

theorem side (hr : 16≤r) (hz : z≤2*r) (b : ¬lit r y z) :
    12*r-9≤y ∧ (z≤r → 13*r-9≤y) ∧ 14*r-9≤y+z ∨
    12*r-9≤y ∧ (z≤r → 13*r-9≤y) ∧ 27*r-9≤2*y+z ∧ z≤r := by
  unfold lit at b
  omega

theorem noSmall (hr : 16≤r) (hq : 1≤q) (hp : q≤p) (su : p+q≤25)
    (b : r*(12*p+13*q-2*p*q)+q*q-9*p≤0) : False := by
  by_cases h : q≤6
  · have := Seams.nn (show 0≤r by omega) (show 0≤12-2*q by omega)
    have := Seams.nn (show 0≤r*(12-2*q) by grind) (show 0≤p by omega)
    have := Seams.nn (show 0≤r-16 by omega) (show 0≤q by omega)
    have := Seams.nn (show 0≤q by omega) (show 0≤q by omega)
    by_cases c : q=1
    · subst q; have := Seams.nn (show 0≤r-16 by omega) (show 0≤p by omega); grind
    grind
  have a := Seams.nn (show 0≤r by omega)
    (Seams.nn (show 0≤2*q-12 by omega) (show 0≤25-q-p by omega))
  have b1 := Seams.nn (show 0≤r-16 by omega)
    (Seams.nn (show 0≤12-q by omega) (show 0≤25-2*q by omega))
  by_cases c : q=12
  · subst q; grind
  have := Seams.nn (show 0≤12-q by omega) (show 0≤33*(12-q)-17 by omega)
  grind

theorem tight (hr : 16≤r) (hp : q≤p) (su : p+q=26)
    (b : r*(13*p+13*q-2*p*q)+q*q-9*p≤0) : False := by
  have := Seams.nn (show 0≤r-16 by omega) (Seams.nn (show 0≤13-q by omega) (show 0≤13-q by omega))
  rw [show p=26-q by omega] at b
  by_cases e : 12≤q
  · have t : q=12 ∨ q=13 := by omega
    rcases t with t|t <;> subst q <;> grind
  have := Seams.nn (show 0≤13-q by omega) (show 0≤33*(13-q)-35 by omega)
  grind

theorem smaller (hr : 16≤r) (hp : q≤p) (su : p+q=26)
    (hz : z≤2*r) (h : ¬lit r y z) (b : y+q*z≤2*r*q) : z≤r := by
  obtain b1|b1 := side hr hz h
  · by_cases e : z≤r
    · exact e
    have := Seams.nn (show 0≤13-q by omega) (show 0≤2*r-z by omega)
    grind
  omega

theorem larger (hr : 16≤r) (hq : 1≤q) (hp : q<p) (su : p+q=26)
    (hL : L≤2*r) (hz : z≤2*r) (bl : ¬lit r x L) (br : ¬lit r y z)
    (eq : x+y+z=27*r-9+q) (shift : L+q=z+p)
    (lx : x+p*L≤2*r*p) (pair : q*x+p*y≤2*r*p*q) : False := by
  have s := side hr hL bl
  have t := side hr hz br
  have bound : p*L≤2*r*p-12*r+9 := by
    have := Seams.nn (show 0≤p-13 by omega) (show 0≤r by omega)
    by_cases e : L≤r
    · have := Seams.nn (show 0≤p by omega) (show 0≤r-L by omega); grind
    omega
  have eqx := congrArg (fun v : Int => q*v) eq
  by_cases e : z≤r
  · apply tight hr (by omega) su
    have := Seams.nn (show 0≤p-q by omega) (show 0≤y+9-13*r by omega)
    have := Seams.nn (show 0≤q by omega) (show 0≤r-z by omega)
    grind
  have yb := Seams.nn (show 0≤p-q by omega) (show 0≤y+z+9-14*r by omega)
  have := congrArg (fun v : Int => p*v) shift
  have f : r*(12*p+13*q-2*p*q+12)+p*q-9*p+(p-q)*(p-q)-9≤0 := by grind
  rw [show q=26-p by omega] at f
  have := Seams.nn (show 0≤r by omega)
    (Seams.nn (show 0≤p-14 by omega) (show 0≤2*p-25 by omega))
  have := Balance.sq (2*p-29)
  grind
end E612.Spacing
