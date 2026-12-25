import Odd.ShearPlans
import Odd.ShearT9Table
import Odd.JointT9Table

namespace E612.Odd.Shear

theorem nine {r : ℕ} (hr : 6443719 ≤ r) : Claim r (9*(3*r-1)) :=
  verified safe9 funded9 Joint.T9.anchored Joint.T9.allRows T9.allRows hr

end E612.Odd.Shear
