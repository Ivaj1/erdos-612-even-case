import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2287 : Slice (row cfg data) 2287 2289 :=
  horizontal cfg data 2287 2 (by decide +kernel)

theorem h2289 : Slice (row cfg data) 2289 2292 :=
  horizontal cfg data 2289 3 (by decide +kernel)

theorem h2292 : Slice (row cfg data) 2292 2295 :=
  horizontal cfg data 2292 3 (by decide +kernel)

theorem h2295 : Slice (row cfg data) 2295 2298 :=
  horizontal cfg data 2295 3 (by decide +kernel)

theorem h2298 : Slice (row cfg data) 2298 2301 :=
  horizontal cfg data 2298 3 (by decide +kernel)

theorem h2301 : Slice (row cfg data) 2301 2305 :=
  horizontal cfg data 2301 4 (by decide +kernel)

theorem h2305 : Slice (row cfg data) 2305 2309 :=
  horizontal cfg data 2305 4 (by decide +kernel)

theorem h2309 : Slice (row cfg data) 2309 2315 :=
  horizontal cfg data 2309 6 (by decide +kernel)

theorem h2315 : Slice (row cfg data) 2315 2321 :=
  horizontal cfg data 2315 6 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
