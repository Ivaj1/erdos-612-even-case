import DockCurve
namespace E612.Dock
set_option maxHeartbeats 18000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem cover (s : Step r L x y z R p q w) (d : p+q+w≤18) (ord : L≤x) :
    face r x L≤reserve r x L := by
  have h := basic s d
  have h1 := border s d ord
  have := s.hL
  have := s.hr
  have ge : 612612000*(x-L)≤room r x L := by
    unfold room capital base tilt
    have aux := Int.mul_nonneg (show 0≤r-4 by omega) (show 0≤8*r-19-x-L by omega)
    by_cases ab : r≤6
    · rcases (show r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl <;> grind
    have a := Int.mul_nonneg (show 0≤r-7 by omega) (show 0≤8*r-19-x-L by omega)
    by_cases e : x+L≤8*r-22
    · have b := Int.mul_nonneg (show 0≤r-7 by omega) (show 0≤8*r-22-x-L by omega)
      grind
    rcases (show x+L=8*r-21 ∨ x+L=8*r-20 ∨ x+L=8*r-19 by omega) with k|k|k <;>
      have t := congrArg (fun a => r*a) k <;> grind
  have ge2 : 612612000*(x-L)+(3*r-1)*plane r x L≤room r x L := by
    unfold room capital base tilt plane
    rcases (show r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind
  have e := Int.mul_le_mul_of_nonneg_left
      (show shade r x L≤max 0 (plane r x L) by unfold shade;omega) (show 0≤3*r-1 by omega)
  unfold face reserve
  rcases (show max 0 (plane r x L)=0 ∨ max 0 (plane r x L)=plane r x L by omega) with f|f <;> rw [f] at e <;> grind

theorem frontPay (s : Step r L x y z R p q w) (d : p+q+w≤18) :
    face r x L≤tent r x L := by
  unfold tent
  split
  · unfold wedge;have := cover s d (by omega);omega
  have a := Int.mul_le_mul_of_nonneg_left
      (show shade r x L + shade r L x≤0 by unfold shade;omega) (show 0≤3*r-1 by have := s.hr;omega)
  unfold wedge face;grind
end E612.Dock
