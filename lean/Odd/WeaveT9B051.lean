import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1708 : Slice (row cfg data) 1708 1715 :=
  horizontal cfg data 1708 7 (by decide +kernel)

theorem h1715 : Slice (row cfg data) 1715 1722 :=
  horizontal cfg data 1715 7 (by decide +kernel)

theorem h1722 : Slice (row cfg data) 1722 1729 :=
  horizontal cfg data 1722 7 (by decide +kernel)

theorem h1729 : Slice (row cfg data) 1729 1736 :=
  horizontal cfg data 1729 7 (by decide +kernel)

theorem h1736 : Slice (row cfg data) 1736 1743 :=
  horizontal cfg data 1736 7 (by decide +kernel)

theorem h1743 : Slice (row cfg data) 1743 1749 :=
  horizontal cfg data 1743 6 (by decide +kernel)

theorem h1749 : Slice (row cfg data) 1749 1756 :=
  horizontal cfg data 1749 7 (by decide +kernel)

theorem h1756 : Slice (row cfg data) 1756 1763 :=
  horizontal cfg data 1756 7 (by decide +kernel)

theorem h1763 : Slice (row cfg data) 1763 1770 :=
  horizontal cfg data 1763 7 (by decide +kernel)

end E612.Odd.Weave.T9
