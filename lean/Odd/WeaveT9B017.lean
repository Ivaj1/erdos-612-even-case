import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h273 : Slice (row cfg data) 273 276 :=
  horizontal cfg data 273 3 (by decide +kernel)

theorem h276 : Slice (row cfg data) 276 279 :=
  horizontal cfg data 276 3 (by decide +kernel)

theorem h279 : Slice (row cfg data) 279 282 :=
  horizontal cfg data 279 3 (by decide +kernel)

theorem h282 : Slice (row cfg data) 282 285 :=
  horizontal cfg data 282 3 (by decide +kernel)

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

end E612.Odd.Weave.T9
