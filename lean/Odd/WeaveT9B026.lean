import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h537 : Slice (row cfg data) 537 540 :=
  horizontal cfg data 537 3 (by decide +kernel)

theorem h540 : Slice (row cfg data) 540 543 :=
  horizontal cfg data 540 3 (by decide +kernel)

theorem h543 : Slice (row cfg data) 543 546 :=
  horizontal cfg data 543 3 (by decide +kernel)

theorem h546 : Slice (row cfg data) 546 549 :=
  horizontal cfg data 546 3 (by decide +kernel)

theorem h549 : Slice (row cfg data) 549 552 :=
  horizontal cfg data 549 3 (by decide +kernel)

theorem h552 : Slice (row cfg data) 552 555 :=
  horizontal cfg data 552 3 (by decide +kernel)

theorem h555 : Slice (row cfg data) 555 558 :=
  horizontal cfg data 555 3 (by decide +kernel)

theorem h558 : Slice (row cfg data) 558 561 :=
  horizontal cfg data 558 3 (by decide +kernel)

theorem h561 : Slice (row cfg data) 561 564 :=
  horizontal cfg data 561 3 (by decide +kernel)

theorem h564 : Slice (row cfg data) 564 567 :=
  horizontal cfg data 564 3 (by decide +kernel)

end E612.Odd.Weave.T9
