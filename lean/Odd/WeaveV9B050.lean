import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1653 : Slice (row cfg data) 1653 1659 :=
  horizontal cfg data 1653 6 (by decide +kernel)

theorem lower1653 : Slice (lower data) 1653 1659 :=
  high data 1653 6 (by decide +kernel)

theorem h1659 : Slice (row cfg data) 1659 1665 :=
  horizontal cfg data 1659 6 (by decide +kernel)

theorem lower1659 : Slice (lower data) 1659 1665 :=
  high data 1659 6 (by decide +kernel)

theorem h1665 : Slice (row cfg data) 1665 1671 :=
  horizontal cfg data 1665 6 (by decide +kernel)

theorem lower1665 : Slice (lower data) 1665 1671 :=
  high data 1665 6 (by decide +kernel)

theorem h1671 : Slice (row cfg data) 1671 1677 :=
  horizontal cfg data 1671 6 (by decide +kernel)

theorem lower1671 : Slice (lower data) 1671 1677 :=
  high data 1671 6 (by decide +kernel)

theorem h1677 : Slice (row cfg data) 1677 1683 :=
  horizontal cfg data 1677 6 (by decide +kernel)

theorem lower1677 : Slice (lower data) 1677 1683 :=
  high data 1677 6 (by decide +kernel)

theorem h1683 : Slice (row cfg data) 1683 1689 :=
  horizontal cfg data 1683 6 (by decide +kernel)

theorem lower1683 : Slice (lower data) 1683 1689 :=
  high data 1683 6 (by decide +kernel)

theorem h1689 : Slice (row cfg data) 1689 1695 :=
  horizontal cfg data 1689 6 (by decide +kernel)

theorem lower1689 : Slice (lower data) 1689 1695 :=
  high data 1689 6 (by decide +kernel)

theorem h1695 : Slice (row cfg data) 1695 1701 :=
  horizontal cfg data 1695 6 (by decide +kernel)

theorem lower1695 : Slice (lower data) 1695 1701 :=
  high data 1695 6 (by decide +kernel)

theorem h1701 : Slice (row cfg data) 1701 1708 :=
  horizontal cfg data 1701 7 (by decide +kernel)

theorem lower1701 : Slice (lower data) 1701 1708 :=
  high data 1701 7 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
