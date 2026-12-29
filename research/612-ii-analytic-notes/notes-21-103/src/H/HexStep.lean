import HexUp
import HexFines
namespace E612.Hex
set_option maxHeartbeats 18000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem red (s : Step r L x y z R p q w) (d : p+q+w<18) :
    tent r R z-tent r x L≤1837836000*cost r p q w := by
  have hr := s.hr
  have := Int.mul_le_mul_of_nonneg_left (paidResolved s d) (show 0≤3*r-1 by omega)
  have := s.left;have := s.right
  rw [symm hr R z,first (flip s) (by omega),first s d]
  unfold cost;grind

theorem mainStep (s : Step r L x y z R p q w) :
    tent r R z-tent r x L≤1837836000*cost r p q w := by
  by_cases c : p+q+w<18
  · exact red s c
  by_cases d : p+q+w=18
  · exact zero s d
  exact up s (by omega)
end E612.Hex
