import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2089 : Slice (row cfg data) 2089 2093 :=
  horizontal cfg data 2089 4 (by decide +kernel)

theorem h2093 : Slice (row cfg data) 2093 2097 :=
  horizontal cfg data 2093 4 (by decide +kernel)

theorem h2097 : Slice (row cfg data) 2097 2101 :=
  horizontal cfg data 2097 4 (by decide +kernel)

theorem h2101 : Slice (row cfg data) 2101 2104 :=
  horizontal cfg data 2101 3 (by decide +kernel)

theorem h2104 : Slice (row cfg data) 2104 2107 :=
  horizontal cfg data 2104 3 (by decide +kernel)

theorem h2107 : Slice (row cfg data) 2107 2110 :=
  horizontal cfg data 2107 3 (by decide +kernel)

theorem h2110 : Slice (row cfg data) 2110 2113 :=
  horizontal cfg data 2110 3 (by decide +kernel)

theorem h2113 : Slice (row cfg data) 2113 2116 :=
  horizontal cfg data 2113 3 (by decide +kernel)

theorem h2116 : Slice (row cfg data) 2116 2119 :=
  horizontal cfg data 2116 3 (by decide +kernel)

theorem h2119 : Slice (row cfg data) 2119 2122 :=
  horizontal cfg data 2119 3 (by decide +kernel)

end E612.Odd.Weave.T9
