import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1770 : Slice (row cfg data) 1770 1777 :=
  horizontal cfg data 1770 7 (by decide +kernel)

theorem h1777 : Slice (row cfg data) 1777 1784 :=
  horizontal cfg data 1777 7 (by decide +kernel)

theorem h1784 : Slice (row cfg data) 1784 1790 :=
  horizontal cfg data 1784 6 (by decide +kernel)

theorem h1790 : Slice (row cfg data) 1790 1796 :=
  horizontal cfg data 1790 6 (by decide +kernel)

theorem h1796 : Slice (row cfg data) 1796 1802 :=
  horizontal cfg data 1796 6 (by decide +kernel)

theorem h1802 : Slice (row cfg data) 1802 1809 :=
  horizontal cfg data 1802 7 (by decide +kernel)

theorem h1809 : Slice (row cfg data) 1809 1816 :=
  horizontal cfg data 1809 7 (by decide +kernel)

theorem h1816 : Slice (row cfg data) 1816 1822 :=
  horizontal cfg data 1816 6 (by decide +kernel)

theorem h1822 : Slice (row cfg data) 1822 1828 :=
  horizontal cfg data 1822 6 (by decide +kernel)

end E612.Odd.Weave.T9
