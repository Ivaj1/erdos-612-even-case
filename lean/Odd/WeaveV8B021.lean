import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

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

theorem h450 : Slice (row cfg data) 450 453 :=
  horizontal cfg data 450 3 (by decide +kernel)

theorem h453 : Slice (row cfg data) 453 456 :=
  horizontal cfg data 453 3 (by decide +kernel)

theorem h456 : Slice (row cfg data) 456 459 :=
  horizontal cfg data 456 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
