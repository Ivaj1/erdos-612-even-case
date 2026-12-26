import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1446 : Slice (row cfg data) 1446 1453 :=
  horizontal cfg data 1446 7 (by decide +kernel)

theorem h1453 : Slice (row cfg data) 1453 1460 :=
  horizontal cfg data 1453 7 (by decide +kernel)

theorem h1460 : Slice (row cfg data) 1460 1468 :=
  horizontal cfg data 1460 8 (by decide +kernel)

theorem h1468 : Slice (row cfg data) 1468 1476 :=
  horizontal cfg data 1468 8 (by decide +kernel)

theorem h1476 : Slice (row cfg data) 1476 1484 :=
  horizontal cfg data 1476 8 (by decide +kernel)

theorem h1484 : Slice (row cfg data) 1484 1492 :=
  horizontal cfg data 1484 8 (by decide +kernel)

theorem h1492 : Slice (row cfg data) 1492 1500 :=
  horizontal cfg data 1492 8 (by decide +kernel)

theorem h1500 : Slice (row cfg data) 1500 1508 :=
  horizontal cfg data 1500 8 (by decide +kernel)

theorem h1508 : Slice (row cfg data) 1508 1516 :=
  horizontal cfg data 1508 8 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
