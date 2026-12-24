import Odd.PulseBridge
import Odd.PulseT8Table

namespace E612.Odd.Pulse
open T8

theorem safe8 : Safe cfg := by decide +kernel

theorem eight {r : ℕ} (hr : 1799402 ≤ r) : Claim r (8*(3*r-1)) :=
  verified safe8 anchored allRows hr

end E612.Odd.Pulse
