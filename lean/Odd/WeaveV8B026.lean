import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h579 : Slice (row cfg data) 579 582 :=
  horizontal cfg data 579 3 (by decide +kernel)

theorem h582 : Slice (row cfg data) 582 585 :=
  horizontal cfg data 582 3 (by decide +kernel)

theorem h585 : Slice (row cfg data) 585 588 :=
  horizontal cfg data 585 3 (by decide +kernel)

theorem h588 : Slice (row cfg data) 588 592 :=
  horizontal cfg data 588 4 (by decide +kernel)

theorem h592 : Slice (row cfg data) 592 596 :=
  horizontal cfg data 592 4 (by decide +kernel)

theorem h596 : Slice (row cfg data) 596 600 :=
  horizontal cfg data 596 4 (by decide +kernel)

theorem h600 : Slice (row cfg data) 600 604 :=
  horizontal cfg data 600 4 (by decide +kernel)

theorem h604 : Slice (row cfg data) 604 607 :=
  horizontal cfg data 604 3 (by decide +kernel)

theorem h607 : Slice (row cfg data) 607 610 :=
  horizontal cfg data 607 3 (by decide +kernel)

theorem h610 : Slice (row cfg data) 610 613 :=
  horizontal cfg data 610 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
