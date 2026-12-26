import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h219 : Slice (row cfg data) 219 222 :=
  horizontal cfg data 219 3 (by decide +kernel)

theorem h222 : Slice (row cfg data) 222 225 :=
  horizontal cfg data 222 3 (by decide +kernel)

theorem h225 : Slice (row cfg data) 225 228 :=
  horizontal cfg data 225 3 (by decide +kernel)

theorem h228 : Slice (row cfg data) 228 231 :=
  horizontal cfg data 228 3 (by decide +kernel)

theorem h231 : Slice (row cfg data) 231 234 :=
  horizontal cfg data 231 3 (by decide +kernel)

theorem h234 : Slice (row cfg data) 234 237 :=
  horizontal cfg data 234 3 (by decide +kernel)

theorem h237 : Slice (row cfg data) 237 240 :=
  horizontal cfg data 237 3 (by decide +kernel)

theorem h240 : Slice (row cfg data) 240 243 :=
  horizontal cfg data 240 3 (by decide +kernel)

theorem h243 : Slice (row cfg data) 243 246 :=
  horizontal cfg data 243 3 (by decide +kernel)

end E612.Odd.Weave.T9
