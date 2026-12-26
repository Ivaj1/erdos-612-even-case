import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1708 : Slice (row cfg data) 1708 1715 :=
  horizontal cfg data 1708 7 (by decide +kernel)

theorem lower1708 : Slice (lower data) 1708 1715 :=
  high data 1708 7 (by decide +kernel)

theorem h1715 : Slice (row cfg data) 1715 1722 :=
  horizontal cfg data 1715 7 (by decide +kernel)

theorem lower1715 : Slice (lower data) 1715 1722 :=
  high data 1715 7 (by decide +kernel)

theorem h1722 : Slice (row cfg data) 1722 1729 :=
  horizontal cfg data 1722 7 (by decide +kernel)

theorem lower1722 : Slice (lower data) 1722 1729 :=
  high data 1722 7 (by decide +kernel)

theorem h1729 : Slice (row cfg data) 1729 1736 :=
  horizontal cfg data 1729 7 (by decide +kernel)

theorem lower1729 : Slice (lower data) 1729 1736 :=
  high data 1729 7 (by decide +kernel)

theorem h1736 : Slice (row cfg data) 1736 1743 :=
  horizontal cfg data 1736 7 (by decide +kernel)

theorem lower1736 : Slice (lower data) 1736 1743 :=
  high data 1736 7 (by decide +kernel)

theorem h1743 : Slice (row cfg data) 1743 1749 :=
  horizontal cfg data 1743 6 (by decide +kernel)

theorem lower1743 : Slice (lower data) 1743 1749 :=
  high data 1743 6 (by decide +kernel)

theorem h1749 : Slice (row cfg data) 1749 1756 :=
  horizontal cfg data 1749 7 (by decide +kernel)

theorem lower1749 : Slice (lower data) 1749 1756 :=
  high data 1749 7 (by decide +kernel)

theorem h1756 : Slice (row cfg data) 1756 1763 :=
  horizontal cfg data 1756 7 (by decide +kernel)

theorem lower1756 : Slice (lower data) 1756 1763 :=
  high data 1756 7 (by decide +kernel)

theorem h1763 : Slice (row cfg data) 1763 1770 :=
  horizontal cfg data 1763 7 (by decide +kernel)

theorem lower1763 : Slice (lower data) 1763 1770 :=
  high data 1763 7 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
