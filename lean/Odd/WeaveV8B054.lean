import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2170 : Slice (row cfg data) 2170 2174 :=
  horizontal cfg data 2170 4 (by decide +kernel)

theorem h2174 : Slice (row cfg data) 2174 2178 :=
  horizontal cfg data 2174 4 (by decide +kernel)

theorem h2178 : Slice (row cfg data) 2178 2182 :=
  horizontal cfg data 2178 4 (by decide +kernel)

theorem h2182 : Slice (row cfg data) 2182 2185 :=
  horizontal cfg data 2182 3 (by decide +kernel)

theorem h2185 : Slice (row cfg data) 2185 2188 :=
  horizontal cfg data 2185 3 (by decide +kernel)

theorem h2188 : Slice (row cfg data) 2188 2191 :=
  horizontal cfg data 2188 3 (by decide +kernel)

theorem h2191 : Slice (row cfg data) 2191 2194 :=
  horizontal cfg data 2191 3 (by decide +kernel)

theorem h2194 : Slice (row cfg data) 2194 2198 :=
  horizontal cfg data 2194 4 (by decide +kernel)

theorem h2198 : Slice (row cfg data) 2198 2201 :=
  horizontal cfg data 2198 3 (by decide +kernel)

theorem h2201 : Slice (row cfg data) 2201 2204 :=
  horizontal cfg data 2201 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
