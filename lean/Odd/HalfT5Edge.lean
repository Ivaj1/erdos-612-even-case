import Odd.HalfT5Table
import Odd.HalfEdge

namespace E612.Odd.HalfT5
open Mesh.Half
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

theorem boundary : border (reuse cert 128 13) := by decide +kernel

theorem reduced {r : ℕ} (hr : 128 ≤ r) : Claim r (5*(3*r-1)) :=
  earlier verified (by decide +kernel) (by decide +kernel) (r:=128) (h:=13)
    (by decide +kernel) (short_enough _ (by decide +kernel)) (by decide) (by decide +kernel) hr boundary

end E612.Odd.HalfT5
