import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h59 : Slice (row cfg data) 59 60 :=
  horizontal cfg data 59 1 (by decide +kernel)

theorem h60 : Slice (row cfg data) 60 61 :=
  horizontal cfg data 60 1 (by decide +kernel)

theorem h61 : Slice (row cfg data) 61 62 :=
  horizontal cfg data 61 1 (by decide +kernel)

theorem h62 : Slice (row cfg data) 62 63 :=
  horizontal cfg data 62 1 (by decide +kernel)

theorem h63 : Slice (row cfg data) 63 64 :=
  horizontal cfg data 63 1 (by decide +kernel)

theorem h64 : Slice (row cfg data) 64 65 :=
  horizontal cfg data 64 1 (by decide +kernel)

theorem h65 : Slice (row cfg data) 65 66 :=
  horizontal cfg data 65 1 (by decide +kernel)

theorem h66 : Slice (row cfg data) 66 67 :=
  horizontal cfg data 66 1 (by decide +kernel)

theorem h67 : Slice (row cfg data) 67 68 :=
  horizontal cfg data 67 1 (by decide +kernel)

theorem h68 : Slice (row cfg data) 68 69 :=
  horizontal cfg data 68 1 (by decide +kernel)

theorem h69 : Slice (row cfg data) 69 70 :=
  horizontal cfg data 69 1 (by decide +kernel)

end E612.Odd.Weave.T9
