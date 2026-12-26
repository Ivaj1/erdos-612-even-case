import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1046 : Slice (row cfg data) 1046 1051 :=
  horizontal cfg data 1046 5 (by decide +kernel)

theorem h1051 : Slice (row cfg data) 1051 1056 :=
  horizontal cfg data 1051 5 (by decide +kernel)

theorem h1056 : Slice (row cfg data) 1056 1061 :=
  horizontal cfg data 1056 5 (by decide +kernel)

theorem h1061 : Slice (row cfg data) 1061 1066 :=
  horizontal cfg data 1061 5 (by decide +kernel)

theorem h1066 : Slice (row cfg data) 1066 1071 :=
  horizontal cfg data 1066 5 (by decide +kernel)

theorem h1071 : Slice (row cfg data) 1071 1076 :=
  horizontal cfg data 1071 5 (by decide +kernel)

theorem h1076 : Slice (row cfg data) 1076 1081 :=
  horizontal cfg data 1076 5 (by decide +kernel)

theorem h1081 : Slice (row cfg data) 1081 1086 :=
  horizontal cfg data 1081 5 (by decide +kernel)

theorem h1086 : Slice (row cfg data) 1086 1091 :=
  horizontal cfg data 1086 5 (by decide +kernel)

end E612.Odd.Weave.T9
