import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h228 : Slice (row cfg data) 228 230 :=
  horizontal cfg data 228 2 (by decide +kernel)

theorem h230 : Slice (row cfg data) 230 232 :=
  horizontal cfg data 230 2 (by decide +kernel)

theorem h232 : Slice (row cfg data) 232 234 :=
  horizontal cfg data 232 2 (by decide +kernel)

theorem h234 : Slice (row cfg data) 234 237 :=
  horizontal cfg data 234 3 (by decide +kernel)

theorem h237 : Slice (row cfg data) 237 240 :=
  horizontal cfg data 237 3 (by decide +kernel)

theorem h240 : Slice (row cfg data) 240 243 :=
  horizontal cfg data 240 3 (by decide +kernel)

theorem h243 : Slice (row cfg data) 243 246 :=
  horizontal cfg data 243 3 (by decide +kernel)

theorem h246 : Slice (row cfg data) 246 249 :=
  horizontal cfg data 246 3 (by decide +kernel)

theorem h249 : Slice (row cfg data) 249 252 :=
  horizontal cfg data 249 3 (by decide +kernel)

theorem h252 : Slice (row cfg data) 252 255 :=
  horizontal cfg data 252 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
