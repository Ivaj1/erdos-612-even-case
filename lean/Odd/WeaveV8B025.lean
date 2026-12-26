import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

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

theorem h567 : Slice (row cfg data) 567 570 :=
  horizontal cfg data 567 3 (by decide +kernel)

theorem h570 : Slice (row cfg data) 570 573 :=
  horizontal cfg data 570 3 (by decide +kernel)

theorem h573 : Slice (row cfg data) 573 576 :=
  horizontal cfg data 573 3 (by decide +kernel)

theorem h576 : Slice (row cfg data) 576 579 :=
  horizontal cfg data 576 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
