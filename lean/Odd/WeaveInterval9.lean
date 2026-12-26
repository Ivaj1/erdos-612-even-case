import Odd.WeaveLink
import Odd.WeaveT9Table

/-! The v13 interval for t = 9. The labels and reserves are checked
inside Lean. Only a lower bound on r remains in the graph theorem. -/
namespace E612.Odd.Weave

theorem valid9 : Reserve.Valid Prism.Reach.nine Link.base9 (Rated.labels T9.data) (Rated.rooms T9.data) :=
  check9 T9.geometry_ok T9.rows_ok

theorem from9 {r : ℕ} (hr : 133482 ≤ r) : Claim r (9*(3*r-1)) :=
  Prism.Reach.from9 valid9 hr

end E612.Odd.Weave
