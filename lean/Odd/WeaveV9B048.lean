import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1534 : Slice (row cfg data) 1534 1541 :=
  horizontal cfg data 1534 7 (by decide +kernel)

theorem lower1534 : Slice (lower data) 1534 1541 :=
  high data 1534 7 (by decide +kernel)

theorem h1541 : Slice (row cfg data) 1541 1548 :=
  horizontal cfg data 1541 7 (by decide +kernel)

theorem lower1541 : Slice (lower data) 1541 1548 :=
  high data 1541 7 (by decide +kernel)

theorem h1548 : Slice (row cfg data) 1548 1555 :=
  horizontal cfg data 1548 7 (by decide +kernel)

theorem lower1548 : Slice (lower data) 1548 1555 :=
  high data 1548 7 (by decide +kernel)

theorem h1555 : Slice (row cfg data) 1555 1562 :=
  horizontal cfg data 1555 7 (by decide +kernel)

theorem lower1555 : Slice (lower data) 1555 1562 :=
  high data 1555 7 (by decide +kernel)

theorem h1562 : Slice (row cfg data) 1562 1569 :=
  horizontal cfg data 1562 7 (by decide +kernel)

theorem lower1562 : Slice (lower data) 1562 1569 :=
  high data 1562 7 (by decide +kernel)

theorem h1569 : Slice (row cfg data) 1569 1576 :=
  horizontal cfg data 1569 7 (by decide +kernel)

theorem lower1569 : Slice (lower data) 1569 1576 :=
  high data 1569 7 (by decide +kernel)

theorem h1576 : Slice (row cfg data) 1576 1583 :=
  horizontal cfg data 1576 7 (by decide +kernel)

theorem lower1576 : Slice (lower data) 1576 1583 :=
  high data 1576 7 (by decide +kernel)

theorem h1583 : Slice (row cfg data) 1583 1590 :=
  horizontal cfg data 1583 7 (by decide +kernel)

theorem lower1583 : Slice (lower data) 1583 1590 :=
  high data 1583 7 (by decide +kernel)

theorem h1590 : Slice (row cfg data) 1590 1597 :=
  horizontal cfg data 1590 7 (by decide +kernel)

theorem lower1590 : Slice (lower data) 1590 1597 :=
  high data 1590 7 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
