import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1828 : Slice (row cfg data) 1828 1834 :=
  horizontal cfg data 1828 6 (by decide +kernel)

theorem h1834 : Slice (row cfg data) 1834 1840 :=
  horizontal cfg data 1834 6 (by decide +kernel)

theorem h1840 : Slice (row cfg data) 1840 1846 :=
  horizontal cfg data 1840 6 (by decide +kernel)

theorem h1846 : Slice (row cfg data) 1846 1852 :=
  horizontal cfg data 1846 6 (by decide +kernel)

theorem h1852 : Slice (row cfg data) 1852 1858 :=
  horizontal cfg data 1852 6 (by decide +kernel)

theorem h1858 : Slice (row cfg data) 1858 1864 :=
  horizontal cfg data 1858 6 (by decide +kernel)

theorem h1864 : Slice (row cfg data) 1864 1870 :=
  horizontal cfg data 1864 6 (by decide +kernel)

theorem h1870 : Slice (row cfg data) 1870 1876 :=
  horizontal cfg data 1870 6 (by decide +kernel)

theorem h1876 : Slice (row cfg data) 1876 1882 :=
  horizontal cfg data 1876 6 (by decide +kernel)

end E612.Odd.Weave.T9
