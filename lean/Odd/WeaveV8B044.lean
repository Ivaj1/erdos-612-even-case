import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1516 : Slice (row cfg data) 1516 1524 :=
  horizontal cfg data 1516 8 (by decide +kernel)

theorem h1524 : Slice (row cfg data) 1524 1532 :=
  horizontal cfg data 1524 8 (by decide +kernel)

theorem h1532 : Slice (row cfg data) 1532 1540 :=
  horizontal cfg data 1532 8 (by decide +kernel)

theorem h1540 : Slice (row cfg data) 1540 1548 :=
  horizontal cfg data 1540 8 (by decide +kernel)

theorem h1548 : Slice (row cfg data) 1548 1556 :=
  horizontal cfg data 1548 8 (by decide +kernel)

theorem h1556 : Slice (row cfg data) 1556 1564 :=
  horizontal cfg data 1556 8 (by decide +kernel)

theorem h1564 : Slice (row cfg data) 1564 1572 :=
  horizontal cfg data 1564 8 (by decide +kernel)

theorem h1572 : Slice (row cfg data) 1572 1580 :=
  horizontal cfg data 1572 8 (by decide +kernel)

theorem h1580 : Slice (row cfg data) 1580 1589 :=
  horizontal cfg data 1580 9 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
