import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h2438 : Slice (row cfg data) 2438 2483 :=
  horizontal cfg data 2438 45 (by decide +kernel)

theorem h2483 : Slice (row cfg data) 2483 2535 :=
  horizontal cfg data 2483 52 (by decide +kernel)

theorem h2535 : Slice (row cfg data) 2535 2598 :=
  horizontal cfg data 2535 63 (by decide +kernel)

theorem h2598 : Slice (row cfg data) 2598 2683 :=
  horizontal cfg data 2598 85 (by decide +kernel)

theorem h2683 : Slice (row cfg data) 2683 2848 :=
  horizontal cfg data 2683 165 (by decide +kernel)

end E612.Odd.Weave.T9
