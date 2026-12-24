import Odd.PulseBridge
import Odd.PulseT9Table

namespace E612.Odd.Pulse
open T9

theorem safe9 : Safe cfg := by decide +kernel

theorem nine {r : ℕ} (hr : 37475205 ≤ r) : Claim r (9*(3*r-1)) :=
  verified safe9 anchored allRows hr

end E612.Odd.Pulse
