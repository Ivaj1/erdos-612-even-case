import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1131 : Slice (row cfg data) 1131 1138 :=
  horizontal cfg data 1131 7 (by decide +kernel)

theorem h1138 : Slice (row cfg data) 1138 1145 :=
  horizontal cfg data 1138 7 (by decide +kernel)

theorem h1145 : Slice (row cfg data) 1145 1152 :=
  horizontal cfg data 1145 7 (by decide +kernel)

theorem h1152 : Slice (row cfg data) 1152 1159 :=
  horizontal cfg data 1152 7 (by decide +kernel)

theorem h1159 : Slice (row cfg data) 1159 1166 :=
  horizontal cfg data 1159 7 (by decide +kernel)

theorem h1166 : Slice (row cfg data) 1166 1173 :=
  horizontal cfg data 1166 7 (by decide +kernel)

theorem h1173 : Slice (row cfg data) 1173 1180 :=
  horizontal cfg data 1173 7 (by decide +kernel)

theorem h1180 : Slice (row cfg data) 1180 1187 :=
  horizontal cfg data 1180 7 (by decide +kernel)

theorem h1187 : Slice (row cfg data) 1187 1194 :=
  horizontal cfg data 1187 7 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
