import MiniBounds
namespace E612.Mini
set_option maxHeartbeats 5300000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem rare (s : Step r L x y z R p q w) (d : p+q+w<15) :
    7≤r ∧ (q=8 ∨ q=9 ∨ q=10) ∧ (p=2 ∨ p=3 ∨ p=4) ∧ (w=2 ∨ w=3 ∨ w=4) := by
  have hr := s.hr;have ru := s.ru;have hp := s.hp;have hw := s.hw
  have := s.hL;have := s.hR;have := s.left;have := s.right
  have := s.triple;have := s.first;have := s.last
  have q0 := (low s).2.2.2 (by omega)
  have a : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
  have b : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 := by omega
  rcases (show q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 by omega) with rfl|rfl|rfl|rfl|rfl <;> grind

theorem room (s : Step r L x y z R p q w) (d : p+q+w≤15) (c : L≤x) :
    wedge r x L=face r x L := by
  have hr := s.hr;have ru := s.ru;have hp := s.hp;have hw := s.hw
  have := s.hL;have := s.hR;have := s.left;have := s.right
  have := s.triple;have := s.first;have := s.last
  have q0 := (low s).2.2.2 d
  have a : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 := by omega
  have b : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 := by omega
  have t : r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by omega
  apply Int.min_eq_left
  unfold face chip reserve top ax byy
  rcases (show q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals grind (branches := 4096)

theorem loose (s : Step r L x y z R p q w) (d : p+q+w≤15) :
    (if L≤x then face r x L else -face r L x) ≤ tent r x L := by
  unfold tent
  split
  · rw [room s d (by omega)];omega
  unfold wedge;omega
end E612.Mini
