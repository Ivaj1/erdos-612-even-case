import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h41 : Slice (row cfg data) 41 42 :=
  horizontal cfg data 41 1 (by decide +kernel)

theorem h42 : Slice (row cfg data) 42 43 :=
  horizontal cfg data 42 1 (by decide +kernel)

theorem h43 : Slice (row cfg data) 43 44 :=
  horizontal cfg data 43 1 (by decide +kernel)

theorem h44 : Slice (row cfg data) 44 45 :=
  horizontal cfg data 44 1 (by decide +kernel)

theorem h45 : Slice (row cfg data) 45 46 :=
  horizontal cfg data 45 1 (by decide +kernel)

theorem h46 : Slice (row cfg data) 46 47 :=
  horizontal cfg data 46 1 (by decide +kernel)

theorem h47 : Slice (row cfg data) 47 48 :=
  horizontal cfg data 47 1 (by decide +kernel)

theorem h48 : Slice (row cfg data) 48 49 :=
  horizontal cfg data 48 1 (by decide +kernel)

theorem h49 : Slice (row cfg data) 49 50 :=
  horizontal cfg data 49 1 (by decide +kernel)

end E612.Odd.Weave.T9
