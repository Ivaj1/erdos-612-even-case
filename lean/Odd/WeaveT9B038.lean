import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h1001 : Slice (row cfg data) 1001 1006 :=
  horizontal cfg data 1001 5 (by decide +kernel)

theorem h1006 : Slice (row cfg data) 1006 1011 :=
  horizontal cfg data 1006 5 (by decide +kernel)

theorem h1011 : Slice (row cfg data) 1011 1016 :=
  horizontal cfg data 1011 5 (by decide +kernel)

theorem h1016 : Slice (row cfg data) 1016 1021 :=
  horizontal cfg data 1016 5 (by decide +kernel)

theorem h1021 : Slice (row cfg data) 1021 1026 :=
  horizontal cfg data 1021 5 (by decide +kernel)

theorem h1026 : Slice (row cfg data) 1026 1031 :=
  horizontal cfg data 1026 5 (by decide +kernel)

theorem h1031 : Slice (row cfg data) 1031 1036 :=
  horizontal cfg data 1031 5 (by decide +kernel)

theorem h1036 : Slice (row cfg data) 1036 1041 :=
  horizontal cfg data 1036 5 (by decide +kernel)

theorem h1041 : Slice (row cfg data) 1041 1046 :=
  horizontal cfg data 1041 5 (by decide +kernel)

end E612.Odd.Weave.T9
