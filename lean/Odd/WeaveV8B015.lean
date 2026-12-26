import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h255 : Slice (row cfg data) 255 258 :=
  horizontal cfg data 255 3 (by decide +kernel)

theorem h258 : Slice (row cfg data) 258 261 :=
  horizontal cfg data 258 3 (by decide +kernel)

theorem h261 : Slice (row cfg data) 261 264 :=
  horizontal cfg data 261 3 (by decide +kernel)

theorem h264 : Slice (row cfg data) 264 267 :=
  horizontal cfg data 264 3 (by decide +kernel)

theorem h267 : Slice (row cfg data) 267 270 :=
  horizontal cfg data 267 3 (by decide +kernel)

theorem h270 : Slice (row cfg data) 270 273 :=
  horizontal cfg data 270 3 (by decide +kernel)

theorem h273 : Slice (row cfg data) 273 276 :=
  horizontal cfg data 273 3 (by decide +kernel)

theorem h276 : Slice (row cfg data) 276 279 :=
  horizontal cfg data 276 3 (by decide +kernel)

theorem h279 : Slice (row cfg data) 279 282 :=
  horizontal cfg data 279 3 (by decide +kernel)

theorem h282 : Slice (row cfg data) 282 285 :=
  horizontal cfg data 282 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
