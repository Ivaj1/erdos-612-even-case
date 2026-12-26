import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h405 : Slice (row cfg data) 405 408 :=
  horizontal cfg data 405 3 (by decide +kernel)

theorem h408 : Slice (row cfg data) 408 411 :=
  horizontal cfg data 408 3 (by decide +kernel)

theorem h411 : Slice (row cfg data) 411 414 :=
  horizontal cfg data 411 3 (by decide +kernel)

theorem h414 : Slice (row cfg data) 414 417 :=
  horizontal cfg data 414 3 (by decide +kernel)

theorem h417 : Slice (row cfg data) 417 420 :=
  horizontal cfg data 417 3 (by decide +kernel)

theorem h420 : Slice (row cfg data) 420 423 :=
  horizontal cfg data 420 3 (by decide +kernel)

theorem h423 : Slice (row cfg data) 423 426 :=
  horizontal cfg data 423 3 (by decide +kernel)

theorem h426 : Slice (row cfg data) 426 429 :=
  horizontal cfg data 426 3 (by decide +kernel)

theorem h429 : Slice (row cfg data) 429 432 :=
  horizontal cfg data 429 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
