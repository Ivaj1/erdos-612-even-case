import CoralQuiet
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

def hard (p q w : Int) := 25*(p+q+w-27)<2*(q-w)-13*(q-p)
theorem rare (s : Step r L x y z R p q w) (a : 28≤p+q+w) (d : hard p q w) :
    (q=9 ∧ p≤26) ∨ (q=10 ∧ p≤23) ∨ (q=11 ∧ p≤20) ∨
    (q=12 ∧ p≤17) ∨ (q=13 ∧ p=14 ∧ w=1) := by
  have :=low s;have :=s.hp;have :=s.hw
  unfold hard at d;omega

theorem rarePlace (s : Step r L x y z R p q w) (a : 28≤p+q+w) (d : hard p q w) :
    19*r+12≤2*R+13*z ∧ 17*r≤2*R+7*z ∧
    (17*r≤2*R+5*z ∨ x≤6*r+6*L-18) := by
  have :=s.triple;have :=s.right;have :=s.left;have :=s.hr;have :=s.hw;have :=s.hz
  rcases rare s a d with ⟨rfl,z0⟩|⟨rfl,z0⟩|⟨rfl,z0⟩|⟨rfl,z0⟩|⟨rfl,rfl,rfl⟩
  · have :=leftMax s z0;omega
  · have :=leftMax s z0;omega
  · have :=leftMax s z0;omega
  · have :=leftMax s z0;omega
  have :=s.first;have :=s.last;omega

theorem rareSize (s : Step r L x y z R p q w) (a : 28≤p+q+w) :
    13*(2*(q-w)-7*(q-p))≤625*(p+q+w-27) ∧
    13*(2*(q-w)-5*(q-p))≤625*(p+q+w-27) ∧
    (13*(2*(q-w)-13*(q-p))≤625*(p+q+w-27) ∨ 6*r+6*L-18<x) := by
  have :=low s;have :=s.hr;have :=s.hp;have :=s.hw
  refine ⟨by omega,by omega,?_⟩
  by_cases u : 13*(2*(q-w)-13*(q-p))≤625*(p+q+w-27)
  · exact .inl u
  right
  rcases (show (q=11 ∧ p=17 ∧ w=1) ∨ (q=12 ∧ p=15 ∧ w=1) by omega)
    with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals have :=s.first;have :=s.last;have :=s.left;have :=s.triple;omega
end E612.Coral
