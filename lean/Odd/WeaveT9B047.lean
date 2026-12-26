import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1471 : Slice (row cfg data) 1471 1478 :=
  horizontal cfg data 1471 7 (by decide +kernel)

theorem h1478 : Slice (row cfg data) 1478 1485 :=
  horizontal cfg data 1478 7 (by decide +kernel)

theorem h1485 : Slice (row cfg data) 1485 1492 :=
  horizontal cfg data 1485 7 (by decide +kernel)

theorem h1492 : Slice (row cfg data) 1492 1499 :=
  horizontal cfg data 1492 7 (by decide +kernel)

theorem h1499 : Slice (row cfg data) 1499 1506 :=
  horizontal cfg data 1499 7 (by decide +kernel)

theorem h1506 : Slice (row cfg data) 1506 1513 :=
  horizontal cfg data 1506 7 (by decide +kernel)

theorem h1513 : Slice (row cfg data) 1513 1520 :=
  horizontal cfg data 1513 7 (by decide +kernel)

theorem h1520 : Slice (row cfg data) 1520 1527 :=
  horizontal cfg data 1520 7 (by decide +kernel)

theorem h1527 : Slice (row cfg data) 1527 1534 :=
  horizontal cfg data 1527 7 (by decide +kernel)

end E612.Odd.Weave.T9
