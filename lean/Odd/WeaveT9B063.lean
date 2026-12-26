import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2234 : Slice (row cfg data) 2234 2236 :=
  horizontal cfg data 2234 2 (by decide +kernel)

theorem h2236 : Slice (row cfg data) 2236 2238 :=
  horizontal cfg data 2236 2 (by decide +kernel)

theorem h2238 : Slice (row cfg data) 2238 2240 :=
  horizontal cfg data 2238 2 (by decide +kernel)

theorem h2240 : Slice (row cfg data) 2240 2243 :=
  horizontal cfg data 2240 3 (by decide +kernel)

theorem h2243 : Slice (row cfg data) 2243 2246 :=
  horizontal cfg data 2243 3 (by decide +kernel)

theorem h2246 : Slice (row cfg data) 2246 2249 :=
  horizontal cfg data 2246 3 (by decide +kernel)

theorem h2249 : Slice (row cfg data) 2249 2252 :=
  horizontal cfg data 2249 3 (by decide +kernel)

theorem h2252 : Slice (row cfg data) 2252 2255 :=
  horizontal cfg data 2252 3 (by decide +kernel)

theorem h2255 : Slice (row cfg data) 2255 2259 :=
  horizontal cfg data 2255 4 (by decide +kernel)

theorem h2259 : Slice (row cfg data) 2259 2264 :=
  horizontal cfg data 2259 5 (by decide +kernel)

end E612.Odd.Weave.T9
