import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1091 : Slice (row cfg data) 1091 1096 :=
  horizontal cfg data 1091 5 (by decide +kernel)

theorem h1096 : Slice (row cfg data) 1096 1101 :=
  horizontal cfg data 1096 5 (by decide +kernel)

theorem h1101 : Slice (row cfg data) 1101 1106 :=
  horizontal cfg data 1101 5 (by decide +kernel)

theorem h1106 : Slice (row cfg data) 1106 1111 :=
  horizontal cfg data 1106 5 (by decide +kernel)

theorem h1111 : Slice (row cfg data) 1111 1116 :=
  horizontal cfg data 1111 5 (by decide +kernel)

theorem h1116 : Slice (row cfg data) 1116 1121 :=
  horizontal cfg data 1116 5 (by decide +kernel)

theorem h1121 : Slice (row cfg data) 1121 1126 :=
  horizontal cfg data 1121 5 (by decide +kernel)

theorem h1126 : Slice (row cfg data) 1126 1131 :=
  horizontal cfg data 1126 5 (by decide +kernel)

theorem h1131 : Slice (row cfg data) 1131 1136 :=
  horizontal cfg data 1131 5 (by decide +kernel)

end E612.Odd.Weave.T9
