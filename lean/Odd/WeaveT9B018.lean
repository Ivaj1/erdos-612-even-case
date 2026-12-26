import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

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

theorem h315 : Slice (row cfg data) 315 318 :=
  horizontal cfg data 315 3 (by decide +kernel)

theorem h318 : Slice (row cfg data) 318 321 :=
  horizontal cfg data 318 3 (by decide +kernel)

theorem h321 : Slice (row cfg data) 321 324 :=
  horizontal cfg data 321 3 (by decide +kernel)

theorem h324 : Slice (row cfg data) 324 327 :=
  horizontal cfg data 324 3 (by decide +kernel)

theorem h327 : Slice (row cfg data) 327 330 :=
  horizontal cfg data 327 3 (by decide +kernel)

end E612.Odd.Weave.T9
