import Odd.JointBridge
import Odd.JointT8Table

namespace E612.Odd.Joint
open T8

set_option maxHeartbeats 12000000 in
theorem safe8 : Safe cfg := by decide +kernel

theorem eight {r : ℕ} (hr : 948168 ≤ r) : Claim r (8*(3*r-1)) :=
  verified safe8 anchored allRows hr

end E612.Odd.Joint
