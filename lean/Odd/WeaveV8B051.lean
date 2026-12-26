import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2053 : Slice (row cfg data) 2053 2058 :=
  horizontal cfg data 2053 5 (by decide +kernel)

theorem h2058 : Slice (row cfg data) 2058 2062 :=
  horizontal cfg data 2058 4 (by decide +kernel)

theorem h2062 : Slice (row cfg data) 2062 2066 :=
  horizontal cfg data 2062 4 (by decide +kernel)

theorem h2066 : Slice (row cfg data) 2066 2070 :=
  horizontal cfg data 2066 4 (by decide +kernel)

theorem h2070 : Slice (row cfg data) 2070 2074 :=
  horizontal cfg data 2070 4 (by decide +kernel)

theorem h2074 : Slice (row cfg data) 2074 2078 :=
  horizontal cfg data 2074 4 (by decide +kernel)

theorem h2078 : Slice (row cfg data) 2078 2082 :=
  horizontal cfg data 2078 4 (by decide +kernel)

theorem h2082 : Slice (row cfg data) 2082 2086 :=
  horizontal cfg data 2082 4 (by decide +kernel)

theorem h2086 : Slice (row cfg data) 2086 2090 :=
  horizontal cfg data 2086 4 (by decide +kernel)

theorem h2090 : Slice (row cfg data) 2090 2094 :=
  horizontal cfg data 2090 4 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
