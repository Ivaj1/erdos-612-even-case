import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h203 : Slice (row cfg data) 203 205 :=
  horizontal cfg data 203 2 (by decide +kernel)

theorem h205 : Slice (row cfg data) 205 208 :=
  horizontal cfg data 205 3 (by decide +kernel)

theorem h208 : Slice (row cfg data) 208 210 :=
  horizontal cfg data 208 2 (by decide +kernel)

theorem h210 : Slice (row cfg data) 210 212 :=
  horizontal cfg data 210 2 (by decide +kernel)

theorem h212 : Slice (row cfg data) 212 215 :=
  horizontal cfg data 212 3 (by decide +kernel)

theorem h215 : Slice (row cfg data) 215 217 :=
  horizontal cfg data 215 2 (by decide +kernel)

theorem h217 : Slice (row cfg data) 217 219 :=
  horizontal cfg data 217 2 (by decide +kernel)

theorem h219 : Slice (row cfg data) 219 221 :=
  horizontal cfg data 219 2 (by decide +kernel)

theorem h221 : Slice (row cfg data) 221 223 :=
  horizontal cfg data 221 2 (by decide +kernel)

theorem h223 : Slice (row cfg data) 223 225 :=
  horizontal cfg data 223 2 (by decide +kernel)

theorem h225 : Slice (row cfg data) 225 228 :=
  horizontal cfg data 225 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
