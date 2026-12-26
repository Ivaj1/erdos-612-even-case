import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g1_127 : Slice (root cfg vals data 1) 127 128 :=
  geometry cfg vals data 1 127 1 (by decide +kernel)

theorem g1_128 : Slice (root cfg vals data 1) 128 129 :=
  geometry cfg vals data 1 128 1 (by decide +kernel)

theorem g1_129 : Slice (root cfg vals data 1) 129 130 :=
  geometry cfg vals data 1 129 1 (by decide +kernel)

theorem g1_130 : Slice (root cfg vals data 1) 130 131 :=
  geometry cfg vals data 1 130 1 (by decide +kernel)

theorem g1_131 : Slice (root cfg vals data 1) 131 132 :=
  geometry cfg vals data 1 131 1 (by decide +kernel)

theorem g1_132 : Slice (root cfg vals data 1) 132 133 :=
  geometry cfg vals data 1 132 1 (by decide +kernel)

theorem g1_133 : Slice (root cfg vals data 1) 133 134 :=
  geometry cfg vals data 1 133 1 (by decide +kernel)

theorem g1_134 : Slice (root cfg vals data 1) 134 135 :=
  geometry cfg vals data 1 134 1 (by decide +kernel)

end E612.Odd.Weave.T9
