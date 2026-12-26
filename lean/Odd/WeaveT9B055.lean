import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1937 : Slice (row cfg data) 1937 1943 :=
  horizontal cfg data 1937 6 (by decide +kernel)

theorem h1943 : Slice (row cfg data) 1943 1950 :=
  horizontal cfg data 1943 7 (by decide +kernel)

theorem h1950 : Slice (row cfg data) 1950 1957 :=
  horizontal cfg data 1950 7 (by decide +kernel)

theorem h1957 : Slice (row cfg data) 1957 1964 :=
  horizontal cfg data 1957 7 (by decide +kernel)

theorem h1964 : Slice (row cfg data) 1964 1971 :=
  horizontal cfg data 1964 7 (by decide +kernel)

theorem h1971 : Slice (row cfg data) 1971 1978 :=
  horizontal cfg data 1971 7 (by decide +kernel)

theorem h1978 : Slice (row cfg data) 1978 1984 :=
  horizontal cfg data 1978 6 (by decide +kernel)

theorem h1984 : Slice (row cfg data) 1984 1990 :=
  horizontal cfg data 1984 6 (by decide +kernel)

theorem h1990 : Slice (row cfg data) 1990 1996 :=
  horizontal cfg data 1990 6 (by decide +kernel)

end E612.Odd.Weave.T9
