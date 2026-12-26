import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h285 : Slice (row cfg data) 285 288 :=
  horizontal cfg data 285 3 (by decide +kernel)

theorem h288 : Slice (row cfg data) 288 291 :=
  horizontal cfg data 288 3 (by decide +kernel)

theorem h291 : Slice (row cfg data) 291 294 :=
  horizontal cfg data 291 3 (by decide +kernel)

theorem h294 : Slice (row cfg data) 294 297 :=
  horizontal cfg data 294 3 (by decide +kernel)

theorem h297 : Slice (row cfg data) 297 300 :=
  horizontal cfg data 297 3 (by decide +kernel)

theorem h300 : Slice (row cfg data) 300 303 :=
  horizontal cfg data 300 3 (by decide +kernel)

theorem h303 : Slice (row cfg data) 303 306 :=
  horizontal cfg data 303 3 (by decide +kernel)

theorem h306 : Slice (row cfg data) 306 309 :=
  horizontal cfg data 306 3 (by decide +kernel)

theorem h309 : Slice (row cfg data) 309 312 :=
  horizontal cfg data 309 3 (by decide +kernel)

theorem h312 : Slice (row cfg data) 312 315 :=
  horizontal cfg data 312 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
