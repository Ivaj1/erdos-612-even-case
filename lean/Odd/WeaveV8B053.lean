import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2130 : Slice (row cfg data) 2130 2134 :=
  horizontal cfg data 2130 4 (by decide +kernel)

theorem h2134 : Slice (row cfg data) 2134 2138 :=
  horizontal cfg data 2134 4 (by decide +kernel)

theorem h2138 : Slice (row cfg data) 2138 2142 :=
  horizontal cfg data 2138 4 (by decide +kernel)

theorem h2142 : Slice (row cfg data) 2142 2146 :=
  horizontal cfg data 2142 4 (by decide +kernel)

theorem h2146 : Slice (row cfg data) 2146 2150 :=
  horizontal cfg data 2146 4 (by decide +kernel)

theorem h2150 : Slice (row cfg data) 2150 2154 :=
  horizontal cfg data 2150 4 (by decide +kernel)

theorem h2154 : Slice (row cfg data) 2154 2158 :=
  horizontal cfg data 2154 4 (by decide +kernel)

theorem h2158 : Slice (row cfg data) 2158 2162 :=
  horizontal cfg data 2158 4 (by decide +kernel)

theorem h2162 : Slice (row cfg data) 2162 2166 :=
  horizontal cfg data 2162 4 (by decide +kernel)

theorem h2166 : Slice (row cfg data) 2166 2170 :=
  horizontal cfg data 2166 4 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
