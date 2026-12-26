import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h420 : Slice (row cfg data) 420 423 :=
  horizontal cfg data 420 3 (by decide +kernel)

theorem h423 : Slice (row cfg data) 423 426 :=
  horizontal cfg data 423 3 (by decide +kernel)

theorem h426 : Slice (row cfg data) 426 429 :=
  horizontal cfg data 426 3 (by decide +kernel)

theorem h429 : Slice (row cfg data) 429 432 :=
  horizontal cfg data 429 3 (by decide +kernel)

theorem h432 : Slice (row cfg data) 432 435 :=
  horizontal cfg data 432 3 (by decide +kernel)

theorem h435 : Slice (row cfg data) 435 438 :=
  horizontal cfg data 435 3 (by decide +kernel)

theorem h438 : Slice (row cfg data) 438 441 :=
  horizontal cfg data 438 3 (by decide +kernel)

theorem h441 : Slice (row cfg data) 441 444 :=
  horizontal cfg data 441 3 (by decide +kernel)

theorem h444 : Slice (row cfg data) 444 447 :=
  horizontal cfg data 444 3 (by decide +kernel)

theorem h447 : Slice (row cfg data) 447 450 :=
  horizontal cfg data 447 3 (by decide +kernel)

end E612.Odd.Weave.T9
