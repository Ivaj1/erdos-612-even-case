import Odd.ShearNine
import Odd.ShearT8Table
import Odd.JointT8Table

namespace E612.Odd.Shear

theorem eight {r : ℕ} (hr : 462872 ≤ r) : Claim r (8*(3*r-1)) :=
  verified safe8 funded8 Joint.T8.anchored Joint.T8.allRows T8.allRows hr

end E612.Odd.Shear
