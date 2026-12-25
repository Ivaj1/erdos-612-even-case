import Odd.HexClaim
import Odd.JointT8Table
import Odd.JointT9Table

namespace E612.Odd.Hex
set_option maxHeartbeats 18000000

def eightPlan : Plan := ⟨Joint.T8.cfg,2498,7576,633137,26010992607656237184⟩
def ninePlan : Plan := ⟨Joint.T9.cfg,22286,66937,8424353,206692164655260233184⟩

theorem safe8 : Safe eightPlan := by decide +kernel
theorem safe9 : Safe ninePlan := by decide +kernel
theorem funded8 : Funded eightPlan := by decide +kernel
theorem funded9 : Funded ninePlan := by decide +kernel

theorem eight {r : ℕ} (hr : 633137 ≤ r) : Claim r (8*(3*r-1)) :=
  verified safe8 funded8 Joint.T8.anchored Joint.T8.allRows hr

theorem nine {r : ℕ} (hr : 8424353 ≤ r) : Claim r (9*(3*r-1)) :=
  verified safe9 funded9 Joint.T9.anchored Joint.T9.allRows hr

end E612.Odd.Hex
