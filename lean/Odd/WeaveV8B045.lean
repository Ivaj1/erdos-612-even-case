import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1589 : Slice (row cfg data) 1589 1597 :=
  horizontal cfg data 1589 8 (by decide +kernel)

theorem h1597 : Slice (row cfg data) 1597 1606 :=
  horizontal cfg data 1597 9 (by decide +kernel)

theorem h1606 : Slice (row cfg data) 1606 1615 :=
  horizontal cfg data 1606 9 (by decide +kernel)

theorem h1615 : Slice (row cfg data) 1615 1624 :=
  horizontal cfg data 1615 9 (by decide +kernel)

theorem h1624 : Slice (row cfg data) 1624 1633 :=
  horizontal cfg data 1624 9 (by decide +kernel)

theorem h1633 : Slice (row cfg data) 1633 1642 :=
  horizontal cfg data 1633 9 (by decide +kernel)

theorem h1642 : Slice (row cfg data) 1642 1651 :=
  horizontal cfg data 1642 9 (by decide +kernel)

theorem h1651 : Slice (row cfg data) 1651 1660 :=
  horizontal cfg data 1651 9 (by decide +kernel)

theorem h1660 : Slice (row cfg data) 1660 1669 :=
  horizontal cfg data 1660 9 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
