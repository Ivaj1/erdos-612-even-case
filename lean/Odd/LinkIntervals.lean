import Odd.LinkPlans
import Odd.LinkTest
import Odd.JointT8Table
import Odd.JointT9Table

/-! Arithmetic of the two plans is checked in Lean. The actual correction
arrays for these two implications are checked outside the kernel. -/
namespace E612.Odd.Link
open Joint
noncomputable def base8 : Sheet eight.s := chart safe8.2.1 T8.anchored T8.allRows
noncomputable def base9 : Sheet nine.s := chart safe9.2.1 T9.anchored T9.allRows

theorem from8 {r : ℕ} {A : Codes} (ok : Valid eight base8 A) (hr : 25255 ≤ r) :
    Claim r (8*(3*r-1)) := graph safe8 paid8 ok hr

theorem from9 {r : ℕ} {A : Codes} (ok : Valid nine base9 A) (hr : 227878 ≤ r) :
    Claim r (9*(3*r-1)) := graph safe9 paid9 ok hr

end E612.Odd.Link
