import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h519 : Slice (row cfg data) 519 522 :=
  horizontal cfg data 519 3 (by decide +kernel)

theorem h522 : Slice (row cfg data) 522 525 :=
  horizontal cfg data 522 3 (by decide +kernel)

theorem h525 : Slice (row cfg data) 525 528 :=
  horizontal cfg data 525 3 (by decide +kernel)

theorem h528 : Slice (row cfg data) 528 531 :=
  horizontal cfg data 528 3 (by decide +kernel)

theorem h531 : Slice (row cfg data) 531 534 :=
  horizontal cfg data 531 3 (by decide +kernel)

theorem h534 : Slice (row cfg data) 534 537 :=
  horizontal cfg data 534 3 (by decide +kernel)

theorem h537 : Slice (row cfg data) 537 540 :=
  horizontal cfg data 537 3 (by decide +kernel)

theorem h540 : Slice (row cfg data) 540 543 :=
  horizontal cfg data 540 3 (by decide +kernel)

theorem h543 : Slice (row cfg data) 543 546 :=
  horizontal cfg data 543 3 (by decide +kernel)

theorem h546 : Slice (row cfg data) 546 549 :=
  horizontal cfg data 546 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
