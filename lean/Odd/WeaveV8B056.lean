import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2235 : Slice (row cfg data) 2235 2238 :=
  horizontal cfg data 2235 3 (by decide +kernel)

theorem h2238 : Slice (row cfg data) 2238 2241 :=
  horizontal cfg data 2238 3 (by decide +kernel)

theorem h2241 : Slice (row cfg data) 2241 2244 :=
  horizontal cfg data 2241 3 (by decide +kernel)

theorem h2244 : Slice (row cfg data) 2244 2247 :=
  horizontal cfg data 2244 3 (by decide +kernel)

theorem h2247 : Slice (row cfg data) 2247 2250 :=
  horizontal cfg data 2247 3 (by decide +kernel)

theorem h2250 : Slice (row cfg data) 2250 2253 :=
  horizontal cfg data 2250 3 (by decide +kernel)

theorem h2253 : Slice (row cfg data) 2253 2256 :=
  horizontal cfg data 2253 3 (by decide +kernel)

theorem h2256 : Slice (row cfg data) 2256 2258 :=
  horizontal cfg data 2256 2 (by decide +kernel)

theorem h2258 : Slice (row cfg data) 2258 2260 :=
  horizontal cfg data 2258 2 (by decide +kernel)

theorem h2260 : Slice (row cfg data) 2260 2262 :=
  horizontal cfg data 2260 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
