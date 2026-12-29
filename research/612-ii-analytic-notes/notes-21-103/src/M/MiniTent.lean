import MiniRed
namespace E612.Mini
set_option maxHeartbeats 5100000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}
theorem red (s : Step r L x y z R p q w) (d : p+q+w<15) :
    tent r R z-tent r x L≤96*cost r p q w := by
  rw [symm s.hr R z]
  have := loose (flip s) (by omega);have := loose s (by omega)
  obtain ⟨hr,hq,hp,hw⟩ := rare s d
  have := s.ru
  have := s.hL;have := s.hR;have := s.left;have := s.right
  have := s.triple;have := s.first;have := s.last
  unfold face chip cost at *
  rcases hq with rfl|rfl|rfl <;> rcases (show r=7 ∨ r=8 by omega) with rfl|rfl
  all_goals grind (branches := 500)

theorem zero (s : Step r L x y z R p q w) (d : p+q+w=15) :
    tent r R z-tent r x L≤96*cost r p q w := by
  have hr := s.hr;have ru := s.ru;have hp := s.hp;have hw := s.hw
  have q0 := (low s).2.2.2 (by omega)
  have u := s.left;have v := s.right
  rw [symm hr R z]
  have a := loose (flip s) (by omega);have b := loose s (by omega)
  have g : p+q+w-15=0 := by omega
  unfold cost face chip at *;rw [g,Int.mul_zero]
  by_cases t : r≤6
  · simp only [ite_eq_left t] at *;grind
  rcases (show r=7 ∨ r=8 by omega) with rfl|rfl <;> grind
end E612.Mini
