import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h50 : Slice (row cfg data) 50 51 :=
  horizontal cfg data 50 1 (by decide +kernel)

theorem h51 : Slice (row cfg data) 51 52 :=
  horizontal cfg data 51 1 (by decide +kernel)

theorem h52 : Slice (row cfg data) 52 53 :=
  horizontal cfg data 52 1 (by decide +kernel)

theorem h53 : Slice (row cfg data) 53 54 :=
  horizontal cfg data 53 1 (by decide +kernel)

theorem h54 : Slice (row cfg data) 54 55 :=
  horizontal cfg data 54 1 (by decide +kernel)

theorem h55 : Slice (row cfg data) 55 56 :=
  horizontal cfg data 55 1 (by decide +kernel)

theorem h56 : Slice (row cfg data) 56 57 :=
  horizontal cfg data 56 1 (by decide +kernel)

theorem h57 : Slice (row cfg data) 57 58 :=
  horizontal cfg data 57 1 (by decide +kernel)

theorem h58 : Slice (row cfg data) 58 59 :=
  horizontal cfg data 58 1 (by decide +kernel)

end E612.Odd.Weave.T9
