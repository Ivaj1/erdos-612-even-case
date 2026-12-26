import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1005 : Slice (row cfg data) 1005 1012 :=
  horizontal cfg data 1005 7 (by decide +kernel)

theorem h1012 : Slice (row cfg data) 1012 1019 :=
  horizontal cfg data 1012 7 (by decide +kernel)

theorem h1019 : Slice (row cfg data) 1019 1026 :=
  horizontal cfg data 1019 7 (by decide +kernel)

theorem h1026 : Slice (row cfg data) 1026 1033 :=
  horizontal cfg data 1026 7 (by decide +kernel)

theorem h1033 : Slice (row cfg data) 1033 1040 :=
  horizontal cfg data 1033 7 (by decide +kernel)

theorem h1040 : Slice (row cfg data) 1040 1047 :=
  horizontal cfg data 1040 7 (by decide +kernel)

theorem h1047 : Slice (row cfg data) 1047 1054 :=
  horizontal cfg data 1047 7 (by decide +kernel)

theorem h1054 : Slice (row cfg data) 1054 1061 :=
  horizontal cfg data 1054 7 (by decide +kernel)

theorem h1061 : Slice (row cfg data) 1061 1068 :=
  horizontal cfg data 1061 7 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
