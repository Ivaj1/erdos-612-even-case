import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1471 : Slice (row cfg data) 1471 1478 :=
  horizontal cfg data 1471 7 (by decide +kernel)

theorem lower1471 : Slice (lower data) 1471 1478 :=
  high data 1471 7 (by decide +kernel)

theorem h1478 : Slice (row cfg data) 1478 1485 :=
  horizontal cfg data 1478 7 (by decide +kernel)

theorem lower1478 : Slice (lower data) 1478 1485 :=
  high data 1478 7 (by decide +kernel)

theorem h1485 : Slice (row cfg data) 1485 1492 :=
  horizontal cfg data 1485 7 (by decide +kernel)

theorem lower1485 : Slice (lower data) 1485 1492 :=
  high data 1485 7 (by decide +kernel)

theorem h1492 : Slice (row cfg data) 1492 1499 :=
  horizontal cfg data 1492 7 (by decide +kernel)

theorem lower1492 : Slice (lower data) 1492 1499 :=
  high data 1492 7 (by decide +kernel)

theorem h1499 : Slice (row cfg data) 1499 1506 :=
  horizontal cfg data 1499 7 (by decide +kernel)

theorem lower1499 : Slice (lower data) 1499 1506 :=
  high data 1499 7 (by decide +kernel)

theorem h1506 : Slice (row cfg data) 1506 1513 :=
  horizontal cfg data 1506 7 (by decide +kernel)

theorem lower1506 : Slice (lower data) 1506 1513 :=
  high data 1506 7 (by decide +kernel)

theorem h1513 : Slice (row cfg data) 1513 1520 :=
  horizontal cfg data 1513 7 (by decide +kernel)

theorem lower1513 : Slice (lower data) 1513 1520 :=
  high data 1513 7 (by decide +kernel)

theorem h1520 : Slice (row cfg data) 1520 1527 :=
  horizontal cfg data 1520 7 (by decide +kernel)

theorem lower1520 : Slice (lower data) 1520 1527 :=
  high data 1520 7 (by decide +kernel)

theorem h1527 : Slice (row cfg data) 1527 1534 :=
  horizontal cfg data 1527 7 (by decide +kernel)

theorem lower1527 : Slice (lower data) 1527 1534 :=
  high data 1527 7 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
