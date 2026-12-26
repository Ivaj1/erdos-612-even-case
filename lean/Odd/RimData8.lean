import Odd.RimPlans
import Odd.RimCheck
import Odd.WeaveV8Data
import Odd.WeaveVertex9

namespace E612.Odd.Rim
open Weave
set_option maxHeartbeats 600000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem row8 : rowOK p8 Rated.U8.data = true := by decide +kernel

theorem floor8 : floorOK p8 Link.base8.P = true := by decide +kernel

end E612.Odd.Rim
