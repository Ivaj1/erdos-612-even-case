import Odd.ShearAverage
import Odd.JointT8Vertices
import Odd.JointT9Vertices

namespace E612.Odd.Shear
open Hex (Plan Safe)
set_option maxHeartbeats 18000000

def eightPlan : Plan := ⟨Joint.T8.cfg,1823,5551,462872,75393929634880147488⟩
def ninePlan : Plan := ⟨Joint.T9.cfg,17044,51211,6443719,603593843719247444736⟩

theorem safe8 : Safe eightPlan := by decide +kernel
theorem safe9 : Safe ninePlan := by decide +kernel
theorem funded8 : Funded eightPlan := by decide +kernel
theorem funded9 : Funded ninePlan := by decide +kernel

end E612.Odd.Shear
