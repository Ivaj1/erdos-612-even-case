import Odd.PrismPlans
import Odd.PrismT8Table
import Odd.PrismT9Table
import Odd.JointT8Table
import Odd.JointT9Table

/-! Unconditional interval theorems. Both sets of tree data are
checked by the kernel, together with the scalar plans. -/
namespace E612.Odd.Prism

theorem from8 {r : ℕ} (hr : 295634 ≤ r) : Claim r (8*(3*r-1)) :=
  uniform safe8 paid8 good8 Joint.T8.anchored Joint.T8.allRows T8.allRows hr

theorem from9 {r : ℕ} (hr : 4991304 ≤ r) : Claim r (9*(3*r-1)) :=
  uniform safe9 paid9 good9 Joint.T9.anchored Joint.T9.allRows T9.allRows hr

end E612.Odd.Prism
