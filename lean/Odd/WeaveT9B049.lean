import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1597 : Slice (row cfg data) 1597 1604 :=
  horizontal cfg data 1597 7 (by decide +kernel)

theorem h1604 : Slice (row cfg data) 1604 1611 :=
  horizontal cfg data 1604 7 (by decide +kernel)

theorem h1611 : Slice (row cfg data) 1611 1617 :=
  horizontal cfg data 1611 6 (by decide +kernel)

theorem h1617 : Slice (row cfg data) 1617 1623 :=
  horizontal cfg data 1617 6 (by decide +kernel)

theorem h1623 : Slice (row cfg data) 1623 1629 :=
  horizontal cfg data 1623 6 (by decide +kernel)

theorem h1629 : Slice (row cfg data) 1629 1635 :=
  horizontal cfg data 1629 6 (by decide +kernel)

theorem h1635 : Slice (row cfg data) 1635 1641 :=
  horizontal cfg data 1635 6 (by decide +kernel)

theorem h1641 : Slice (row cfg data) 1641 1647 :=
  horizontal cfg data 1641 6 (by decide +kernel)

theorem h1647 : Slice (row cfg data) 1647 1653 :=
  horizontal cfg data 1647 6 (by decide +kernel)

end E612.Odd.Weave.T9
