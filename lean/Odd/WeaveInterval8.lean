import Odd.WeaveLink
import Odd.WeaveT8Table

/-! The v13 interval for t = 8. The labels and reserves are checked
inside Lean. Only a lower bound on r remains in the graph theorem. -/
namespace E612.Odd.Weave

theorem valid8 : Reserve.Valid Prism.Reach.eight Link.base8 (Rated.labels T8.data) (Rated.rooms T8.data) :=
  check8 T8.geometry_ok T8.rows_ok

theorem from8 {r : ℕ} (hr : 15180 ≤ r) : Claim r (8*(3*r-1)) :=
  Prism.Reach.from8 valid8 hr

end E612.Odd.Weave
