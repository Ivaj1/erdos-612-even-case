import Odd.JointBridge
import Odd.JointT9Table

namespace E612.Odd.Joint
open T9

set_option maxHeartbeats 12000000 in
theorem safe9 : Safe cfg := by decide +kernel

theorem nine {r : ℕ} (hr : 12633107 ≤ r) : Claim r (9*(3*r-1)) :=
  verified safe9 anchored allRows hr

end E612.Odd.Joint
