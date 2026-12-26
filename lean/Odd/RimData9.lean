import Odd.RimPlans
import Odd.RimCheck
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Rim
open Weave
set_option maxHeartbeats 600000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem row9 : rowOK p9 Rated.U9.data = true := by decide +kernel

theorem floor9 : floorOK p9 (Adaptive.plane Rated.U9.vals) = true := by decide +kernel

end E612.Odd.Rim
