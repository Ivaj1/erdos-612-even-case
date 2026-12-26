import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1597 : Slice (row cfg data) 1597 1604 :=
  horizontal cfg data 1597 7 (by decide +kernel)

theorem lower1597 : Slice (lower data) 1597 1604 :=
  high data 1597 7 (by decide +kernel)

theorem h1604 : Slice (row cfg data) 1604 1611 :=
  horizontal cfg data 1604 7 (by decide +kernel)

theorem lower1604 : Slice (lower data) 1604 1611 :=
  high data 1604 7 (by decide +kernel)

theorem h1611 : Slice (row cfg data) 1611 1617 :=
  horizontal cfg data 1611 6 (by decide +kernel)

theorem lower1611 : Slice (lower data) 1611 1617 :=
  high data 1611 6 (by decide +kernel)

theorem h1617 : Slice (row cfg data) 1617 1623 :=
  horizontal cfg data 1617 6 (by decide +kernel)

theorem lower1617 : Slice (lower data) 1617 1623 :=
  high data 1617 6 (by decide +kernel)

theorem h1623 : Slice (row cfg data) 1623 1629 :=
  horizontal cfg data 1623 6 (by decide +kernel)

theorem lower1623 : Slice (lower data) 1623 1629 :=
  high data 1623 6 (by decide +kernel)

theorem h1629 : Slice (row cfg data) 1629 1635 :=
  horizontal cfg data 1629 6 (by decide +kernel)

theorem lower1629 : Slice (lower data) 1629 1635 :=
  high data 1629 6 (by decide +kernel)

theorem h1635 : Slice (row cfg data) 1635 1641 :=
  horizontal cfg data 1635 6 (by decide +kernel)

theorem lower1635 : Slice (lower data) 1635 1641 :=
  high data 1635 6 (by decide +kernel)

theorem h1641 : Slice (row cfg data) 1641 1647 :=
  horizontal cfg data 1641 6 (by decide +kernel)

theorem lower1641 : Slice (lower data) 1641 1647 :=
  high data 1641 6 (by decide +kernel)

theorem h1647 : Slice (row cfg data) 1647 1653 :=
  horizontal cfg data 1647 6 (by decide +kernel)

theorem lower1647 : Slice (lower data) 1647 1653 :=
  high data 1647 6 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
