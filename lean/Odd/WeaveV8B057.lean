import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2262 : Slice (row cfg data) 2262 2265 :=
  horizontal cfg data 2262 3 (by decide +kernel)

theorem h2265 : Slice (row cfg data) 2265 2268 :=
  horizontal cfg data 2265 3 (by decide +kernel)

theorem h2268 : Slice (row cfg data) 2268 2270 :=
  horizontal cfg data 2268 2 (by decide +kernel)

theorem h2270 : Slice (row cfg data) 2270 2273 :=
  horizontal cfg data 2270 3 (by decide +kernel)

theorem h2273 : Slice (row cfg data) 2273 2276 :=
  horizontal cfg data 2273 3 (by decide +kernel)

theorem h2276 : Slice (row cfg data) 2276 2279 :=
  horizontal cfg data 2276 3 (by decide +kernel)

theorem h2279 : Slice (row cfg data) 2279 2282 :=
  horizontal cfg data 2279 3 (by decide +kernel)

theorem h2282 : Slice (row cfg data) 2282 2285 :=
  horizontal cfg data 2282 3 (by decide +kernel)

theorem h2285 : Slice (row cfg data) 2285 2287 :=
  horizontal cfg data 2285 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
