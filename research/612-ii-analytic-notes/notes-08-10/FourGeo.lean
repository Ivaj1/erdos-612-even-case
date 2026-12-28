import Cycle
/-! Geometry for side excesses at least four. -/
namespace E612.Fours
open Seams Mixed Charges Ledger
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C H : Int}
variable {c : Int}

def Gate (r A B : Int) : Prop :=
  A+B≤13*r-40 ∧ A≤9*r-30 ∧
  (40*(A-B)≤190*B ∨ 230*A-210*B≤1065*r-1605)

theorem gate (s : Step r L x y z R p q w) (m : p+q+w≤27)
    (pp : 4≤p) (ww : 4≤w) : Gate r x L := by
  have q0 := (minimum_cap s).1 m
  have hr := s.hr; have a := s.left; have b := s.right
  have h := s.triple; have e := s.first; have hp := s.hL
  obtain ⟨_,_,g,l⟩ := sum_pair s
  have cs := Seams.nn (show 0≤27-q-p-w by omega) g
  have cx := Seams.nn (show 0≤23-q-p by omega) g
  have st : q*(x+z)≤(27-q)*(x+z+(2*q-27)*r+9-q) := by grind
  have yx : q*x≤(23-q)*(x+z+(2*q-27)*r+9-q) := by
    rw [show x+z+(2*q-27)*r+9-q=2*r*q-y by grind] at cx ⊢
    grind
  unfold Gate
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem innerGate (s : Step r L x y z R p q w) (m : p+q+w≤26)
    (pp : 4≤p) (ww : 4≤w) :
    3*(x+L)≤25*r-35 ∧ 190*x+20*L≤1065*r-1605 := by
  have q0 := (minimum_cap s).1 (by omega)
  have hr := s.hr; have a := s.left; have b := s.right
  have h := s.triple; have e := s.first; have hp := s.hL
  obtain ⟨_,_,g,l⟩ := sum_pair s
  have cs := Seams.nn (show 0≤26-q-p-w by omega) g
  have cx := Seams.nn (show 0≤22-q-p by omega) g
  have st : q*(x+z)≤(26-q)*(x+z+(2*q-27)*r+9-q) := by grind
  have yx : q*x≤(22-q)*(x+z+(2*q-27)*r+9-q) := by
    rw [show x+z+(2*q-27)*r+9-q=2*r*q-y by grind] at cx ⊢
    grind
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 by omega)
    with rfl|rfl|rfl|rfl|rfl <;> omega

theorem deep (s : Step r L x y z R p q w) (m : p+q+w≤25)
    (pp : 4≤p) (ww : 4≤w) : 480*x-120*L≤1500*r-2100 ∧ (40≤r → 504*x-144*L≤1500*r-2100) := by
  have q0 := (minimum_cap s).1 (by omega)
  have hr := s.hr; have a := s.left; have b := s.right
  have h := s.triple; have e := s.first; have hp := s.hL
  obtain ⟨_,_,g,l⟩ := sum_pair s
  have cs := Seams.nn (show 0≤25-q-p-w by omega) g
  have cx := Seams.nn (show 0≤21-q-p by omega) g
  have st : q*(x+z)≤(25-q)*(x+z+(2*q-27)*r+9-q) := by grind
  have yx : q*x≤(21-q)*(x+z+(2*q-27)*r+9-q) := by
    rw [show x+z+(2*q-27)*r+9-q=2*r*q-y by grind] at cx ⊢
    grind
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 by omega)
    with rfl|rfl|rfl|rfl <;> omega

theorem flip (s : Step r L x y z R p q w) : Step r R z y x L w q p :=
  ⟨s.hr,s.hR,s.hz,s.hy,s.hx,s.hL,s.hw,s.hq,s.hp,by have := s.triple; omega,
    s.right,s.left,by have := s.last; grind,by have := s.first; grind,by have := s.finish; unfold lit at *; omega,
    by have := s.start; unfold lit at *; omega⟩
end E612.Fours
