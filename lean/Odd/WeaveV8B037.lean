import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1068 : Slice (row cfg data) 1068 1075 :=
  horizontal cfg data 1068 7 (by decide +kernel)

theorem h1075 : Slice (row cfg data) 1075 1082 :=
  horizontal cfg data 1075 7 (by decide +kernel)

theorem h1082 : Slice (row cfg data) 1082 1089 :=
  horizontal cfg data 1082 7 (by decide +kernel)

theorem h1089 : Slice (row cfg data) 1089 1096 :=
  horizontal cfg data 1089 7 (by decide +kernel)

theorem h1096 : Slice (row cfg data) 1096 1103 :=
  horizontal cfg data 1096 7 (by decide +kernel)

theorem h1103 : Slice (row cfg data) 1103 1110 :=
  horizontal cfg data 1103 7 (by decide +kernel)

theorem h1110 : Slice (row cfg data) 1110 1117 :=
  horizontal cfg data 1110 7 (by decide +kernel)

theorem h1117 : Slice (row cfg data) 1117 1124 :=
  horizontal cfg data 1117 7 (by decide +kernel)

theorem h1124 : Slice (row cfg data) 1124 1131 :=
  horizontal cfg data 1124 7 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
