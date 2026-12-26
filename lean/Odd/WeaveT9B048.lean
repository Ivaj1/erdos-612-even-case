import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1534 : Slice (row cfg data) 1534 1541 :=
  horizontal cfg data 1534 7 (by decide +kernel)

theorem h1541 : Slice (row cfg data) 1541 1548 :=
  horizontal cfg data 1541 7 (by decide +kernel)

theorem h1548 : Slice (row cfg data) 1548 1555 :=
  horizontal cfg data 1548 7 (by decide +kernel)

theorem h1555 : Slice (row cfg data) 1555 1562 :=
  horizontal cfg data 1555 7 (by decide +kernel)

theorem h1562 : Slice (row cfg data) 1562 1569 :=
  horizontal cfg data 1562 7 (by decide +kernel)

theorem h1569 : Slice (row cfg data) 1569 1576 :=
  horizontal cfg data 1569 7 (by decide +kernel)

theorem h1576 : Slice (row cfg data) 1576 1583 :=
  horizontal cfg data 1576 7 (by decide +kernel)

theorem h1583 : Slice (row cfg data) 1583 1590 :=
  horizontal cfg data 1583 7 (by decide +kernel)

theorem h1590 : Slice (row cfg data) 1590 1597 :=
  horizontal cfg data 1590 7 (by decide +kernel)

end E612.Odd.Weave.T9
