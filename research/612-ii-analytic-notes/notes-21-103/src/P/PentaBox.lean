import PentaRed
namespace E612.Penta
set_option maxHeartbeats 3800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def roof (r : Int) := if r≤11 then 75*r-240 else 75*r-254

theorem geometry (s : Step r L x y z R p q w) (d : p+q+w<15) (c : L<x) :
    2*x≤3*r-4 ∨
    (L≤r ∧ 8*x+max (-4) (8*L-6*r)+min (39*r) (16*x+14*r)≤roof r) ∨
    (8*x+32*L+96*(15-p-q-w)≤roof r ∧
      96*(15-p-q-w)≤32*(q-p)-8*(q-w)) := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw;have hL := s.hL
  have h := s.left
  have q0 := (low s).2.2.2 (by omega)
  obtain ⟨a,b⟩ := caps s (by omega)
  have hh := (atMost s d).2.2.2.2.1
  by_cases m : p+q+w≤12
  · left;omega
  clear hh
  rcases (show p+w=14-q ∨ p+w=13-q by omega) with h0|h0
  all_goals rcases (show q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 by omega) with rfl|rfl|rfl|rfl|rfl
  all_goals have he : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
  all_goals unfold roof
  all_goals grind

theorem room (s : Step r L x y z R p q w) (d : p+q+w<15) (c : L<x) :
    8*x+32*L+curve r x-curve r L≤roof r ∨
    (8*x+32*L+96*(15-p-q-w)≤roof r ∧
      96*(15-p-q-w)≤32*(q-p)-8*(q-w)) := by
  have hr := s.hr;have hL := s.hL
  rcases geometry s d c with a|⟨a,b⟩|t
  · left
    rcases (show r=9 ∨ r=10 ∨ r=11 ∨ 12≤r by omega) with rfl|rfl|rfl|h <;> unfold roof curve <;> omega
  · left;unfold curve;omega
  exact Or.inr t
end E612.Penta
