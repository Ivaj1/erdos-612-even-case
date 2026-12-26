import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h390 : Slice (row cfg data) 390 393 :=
  horizontal cfg data 390 3 (by decide +kernel)

theorem h393 : Slice (row cfg data) 393 396 :=
  horizontal cfg data 393 3 (by decide +kernel)

theorem h396 : Slice (row cfg data) 396 399 :=
  horizontal cfg data 396 3 (by decide +kernel)

theorem h399 : Slice (row cfg data) 399 402 :=
  horizontal cfg data 399 3 (by decide +kernel)

theorem h402 : Slice (row cfg data) 402 405 :=
  horizontal cfg data 402 3 (by decide +kernel)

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

end E612.Odd.Weave.T9
