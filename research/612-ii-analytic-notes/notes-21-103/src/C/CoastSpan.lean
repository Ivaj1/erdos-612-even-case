import MidHeavy
namespace E612.Coast
open Mid
set_option maxHeartbeats 8200000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B C D n j k c K : Int} 

def tip (p q w : Int) : Prop := q=11 ∧ (p=17 ∧ w=1 ∨ p=1 ∧ w=17)

theorem thresholds (s : Jump r L x y z R p q w) (e : p+q+w=29) :
    (q=11 → 90*r+36≤7*(x+z)) ∧ (q=12 → 51*r+51≤5*(x+z)) ∧
      (q=13 → 16*r+64≤3*(x+z)) := by
  have a := s.first;have b := s.last;have d := s.triple
  have g : q*(x+z)≤(29-q)*(2*r*q-y) := by
    rw [show 29-q=p+w by omega]
    grind
  constructor
  · intro h; subst q; omega
  constructor <;> intro h <;> subst q <;> omega

theorem outer (s : Jump r L x y z R p q w) (e : tip p q w) :
    90*r+36≤7*(x+z) := by
  unfold tip at e
  exact (thresholds s (by omega)).1 e.1

theorem localize (s : Jump r L x y z R 17 11 1) :
    90*r+36≤7*(x+z) ∧ 11*z≤x+z-5*r-2 ∧ 11*x≤17*(x+z-5*r-2) ∧
    L=z+6 ∧ R=x-10 := by
  have := s.left; have := s.right
  have := outer s (by unfold tip;omega)
  have := s.first; have := s.last; have := s.triple
  omega

theorem drift (s : Jump r L x y z R p q w) (e : 29≤p+q+w) :
    let m := p+q+w-27
    2*(p-w) ≤ 16*m ∧
    (7*(x+z)<90*r+36 → 2*(p-w)≤15*m) ∧
    (5*(x+z)<51*r+51 → 2*(p-w)≤14*m) ∧
    (3*(x+z)<16*r+64 → 2*(p-w)≤13*m) := by
  have l := below s
  unfold low at l
  have := s.hp;have := s.hw;have := s.hr
  dsimp only
  by_cases a : p+q+w=29
  · have t := thresholds s a
    have b : 11≤q := by omega
    omega
  by_cases t : q=7
  · omega
  omega

theorem maxThree (s : Jump r L x y z R p q w) (e : 30≤p+q+w) :
    3*(p-w)≤17*(p+q+w-27) := by
  have l := below s
  unfold low at l
  have := s.hp;have := s.hw
  by_cases t : q≤10
  · rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 by omega) with rfl|rfl|rfl|rfl <;> omega
  omega
end E612.Coast
