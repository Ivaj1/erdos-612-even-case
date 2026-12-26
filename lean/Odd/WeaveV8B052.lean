import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2094 : Slice (row cfg data) 2094 2098 :=
  horizontal cfg data 2094 4 (by decide +kernel)

theorem h2098 : Slice (row cfg data) 2098 2102 :=
  horizontal cfg data 2098 4 (by decide +kernel)

theorem h2102 : Slice (row cfg data) 2102 2106 :=
  horizontal cfg data 2102 4 (by decide +kernel)

theorem h2106 : Slice (row cfg data) 2106 2110 :=
  horizontal cfg data 2106 4 (by decide +kernel)

theorem h2110 : Slice (row cfg data) 2110 2114 :=
  horizontal cfg data 2110 4 (by decide +kernel)

theorem h2114 : Slice (row cfg data) 2114 2118 :=
  horizontal cfg data 2114 4 (by decide +kernel)

theorem h2118 : Slice (row cfg data) 2118 2122 :=
  horizontal cfg data 2118 4 (by decide +kernel)

theorem h2122 : Slice (row cfg data) 2122 2126 :=
  horizontal cfg data 2122 4 (by decide +kernel)

theorem h2126 : Slice (row cfg data) 2126 2130 :=
  horizontal cfg data 2126 4 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
