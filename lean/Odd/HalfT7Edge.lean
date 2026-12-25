import Odd.HalfT7Table
import Odd.HalfEdge

namespace E612.Odd.HalfT7
open Mesh.Half
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

theorem boundary : border (reuse cert 757 19) := by decide +kernel

theorem reduced {r : ℕ} (hr : 757 ≤ r) : Claim r (7*(3*r-1)) :=
  earlier verified (by decide +kernel) (by decide +kernel) (r:=757) (h:=19)
    (by decide +kernel) (short_enough _ (by decide +kernel)) (by decide) (by decide +kernel) hr boundary

end E612.Odd.HalfT7
