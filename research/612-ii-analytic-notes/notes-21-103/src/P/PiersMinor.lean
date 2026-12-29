import PiersSlope
namespace E612.Piers
open E612.Dock (Step cost lit low flip)
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem narrow3 (s : Window 3 L x y z R p q w) (d : fine 3 p q w y z<0) :
    w=1 ∧ 9≤p ∧ p≤14 ∧ 7≤q ∧ q≤9 ∧ 32≤y := by
  have neg : minor 3 80 576 148 108 324 (-1088) 23 p q w y<0 := by
    have := project3 s;omega
  have j := enough s;have e:=s.stop;have a:=s.mark;unfold lit at e a
  have hw:=s.hw;have h:=s.triple;have :=s.left;have :=s.right;have :=s.hx;have :=s.hz
  have l : 26≤y ∧ y≤46+q ∧ y≤24+p := by omega
  unfold minor at neg
  by_cases big : 15≤q
  · have := Int.mul_nonneg (show 0≤q-15 by omega) (show 0≤q-15 by omega)
    have := Int.mul_nonneg (show 0≤q-15 by omega) (show 0≤y-26 by omega)
    have := Int.mul_nonneg (show 0≤q-15 by omega) (show 0≤46+q-y by omega)
    have := Int.mul_nonneg (show 0≤q by omega) (show 0≤p+3*(w-1)+24-y by omega)
    grind
  rcases (show q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals omega

theorem narrow4 (s : Window 4 L x y z R p q w) (d : fine 4 p q w y z<0) :
    w=1 ∧ 9≤p ∧ p≤14 ∧ 8≤q ∧ q≤9 ∧ 42≤y := by
  have neg : minor 4 192 792 188 192 576 (-2736) 31 p q w y<0 := by
    have := project4 s;omega
  have j := enough s;have e:=s.stop;have a:=s.mark;unfold lit at e a
  have hw:=s.hw;have h:=s.triple;have :=s.left;have :=s.right;have :=s.hx;have :=s.hz
  have l : 35≤y ∧ y≤64+q ∧ y≤33+p := by omega
  unfold minor at neg
  by_cases big : 15≤q
  · have := Int.mul_nonneg (show 0≤q-15 by omega) (show 0≤q-15 by omega)
    have := Int.mul_nonneg (show 0≤q-15 by omega) (show 0≤y-35 by omega)
    have := Int.mul_nonneg (show 0≤q-15 by omega) (show 0≤64+q-y by omega)
    have := Int.mul_nonneg (show 0≤q by omega) (show 0≤p+3*(w-1)+33-y by omega)
    grind
  rcases (show q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals omega

theorem narrow5 (s : Window 5 L x y z R p q w) (d : fine 5 p q w y z<0) :
    w=1 ∧ 9≤p ∧ p≤14 ∧ q=8 ∧ 52≤y := by
  have neg : minor 5 168 1008 204 300 900 (-5928) 38 p q w y<0 := by
    have := project5 s;omega
  have j := enough s;have e:=s.stop;have a:=s.mark;unfold lit at e a
  have hw:=s.hw;have h:=s.triple;have :=s.left;have :=s.right;have :=s.hx;have :=s.hz
  have l : 44≤y ∧ y≤82+q ∧ y≤42+p := by omega
  unfold minor at neg
  by_cases big : 15≤q
  · have := Int.mul_nonneg (show 0≤q-15 by omega) (show 0≤q-15 by omega)
    have := Int.mul_nonneg (show 0≤q-15 by omega) (show 0≤y-44 by omega)
    have := Int.mul_nonneg (show 0≤q-15 by omega) (show 0≤82+q-y by omega)
    have := Int.mul_nonneg (show 0≤q by omega) (show 0≤p+3*(w-1)+42-y by omega)
    grind
  rcases (show q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals omega

end E612.Piers
