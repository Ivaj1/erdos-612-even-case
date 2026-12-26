import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1669 : Slice (row cfg data) 1669 1679 :=
  horizontal cfg data 1669 10 (by decide +kernel)

theorem h1679 : Slice (row cfg data) 1679 1689 :=
  horizontal cfg data 1679 10 (by decide +kernel)

theorem h1689 : Slice (row cfg data) 1689 1699 :=
  horizontal cfg data 1689 10 (by decide +kernel)

theorem h1699 : Slice (row cfg data) 1699 1709 :=
  horizontal cfg data 1699 10 (by decide +kernel)

theorem h1709 : Slice (row cfg data) 1709 1719 :=
  horizontal cfg data 1709 10 (by decide +kernel)

theorem h1719 : Slice (row cfg data) 1719 1729 :=
  horizontal cfg data 1719 10 (by decide +kernel)

theorem h1729 : Slice (row cfg data) 1729 1739 :=
  horizontal cfg data 1729 10 (by decide +kernel)

theorem h1739 : Slice (row cfg data) 1739 1749 :=
  horizontal cfg data 1739 10 (by decide +kernel)

theorem h1749 : Slice (row cfg data) 1749 1759 :=
  horizontal cfg data 1749 10 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
