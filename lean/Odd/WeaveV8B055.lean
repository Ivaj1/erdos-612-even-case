import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2204 : Slice (row cfg data) 2204 2208 :=
  horizontal cfg data 2204 4 (by decide +kernel)

theorem h2208 : Slice (row cfg data) 2208 2212 :=
  horizontal cfg data 2208 4 (by decide +kernel)

theorem h2212 : Slice (row cfg data) 2212 2216 :=
  horizontal cfg data 2212 4 (by decide +kernel)

theorem h2216 : Slice (row cfg data) 2216 2220 :=
  horizontal cfg data 2216 4 (by decide +kernel)

theorem h2220 : Slice (row cfg data) 2220 2223 :=
  horizontal cfg data 2220 3 (by decide +kernel)

theorem h2223 : Slice (row cfg data) 2223 2226 :=
  horizontal cfg data 2223 3 (by decide +kernel)

theorem h2226 : Slice (row cfg data) 2226 2229 :=
  horizontal cfg data 2226 3 (by decide +kernel)

theorem h2229 : Slice (row cfg data) 2229 2232 :=
  horizontal cfg data 2229 3 (by decide +kernel)

theorem h2232 : Slice (row cfg data) 2232 2235 :=
  horizontal cfg data 2232 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
