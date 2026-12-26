import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1882 : Slice (row cfg data) 1882 1888 :=
  horizontal cfg data 1882 6 (by decide +kernel)

theorem h1888 : Slice (row cfg data) 1888 1894 :=
  horizontal cfg data 1888 6 (by decide +kernel)

theorem h1894 : Slice (row cfg data) 1894 1900 :=
  horizontal cfg data 1894 6 (by decide +kernel)

theorem h1900 : Slice (row cfg data) 1900 1906 :=
  horizontal cfg data 1900 6 (by decide +kernel)

theorem h1906 : Slice (row cfg data) 1906 1912 :=
  horizontal cfg data 1906 6 (by decide +kernel)

theorem h1912 : Slice (row cfg data) 1912 1918 :=
  horizontal cfg data 1912 6 (by decide +kernel)

theorem h1918 : Slice (row cfg data) 1918 1924 :=
  horizontal cfg data 1918 6 (by decide +kernel)

theorem h1924 : Slice (row cfg data) 1924 1931 :=
  horizontal cfg data 1924 7 (by decide +kernel)

theorem h1931 : Slice (row cfg data) 1931 1937 :=
  horizontal cfg data 1931 6 (by decide +kernel)

end E612.Odd.Weave.T9
