import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g0_0 : Slice (root cfg vals data 0) 0 108 :=
  geometry cfg vals data 0 0 108 (by decide +kernel)

theorem g0_108 : Slice (root cfg vals data 0) 108 119 :=
  geometry cfg vals data 0 108 11 (by decide +kernel)

theorem g0_119 : Slice (root cfg vals data 0) 119 123 :=
  geometry cfg vals data 0 119 4 (by decide +kernel)

theorem g0_123 : Slice (root cfg vals data 0) 123 127 :=
  geometry cfg vals data 0 123 4 (by decide +kernel)

theorem g0_127 : Slice (root cfg vals data 0) 127 129 :=
  geometry cfg vals data 0 127 2 (by decide +kernel)

theorem g0_129 : Slice (root cfg vals data 0) 129 131 :=
  geometry cfg vals data 0 129 2 (by decide +kernel)

theorem g0_131 : Slice (root cfg vals data 0) 131 133 :=
  geometry cfg vals data 0 131 2 (by decide +kernel)

theorem g0_133 : Slice (root cfg vals data 0) 133 134 :=
  geometry cfg vals data 0 133 1 (by decide +kernel)

theorem g0_134 : Slice (root cfg vals data 0) 134 135 :=
  geometry cfg vals data 0 134 1 (by decide +kernel)

theorem g0_135 : Slice (root cfg vals data 0) 135 136 :=
  geometry cfg vals data 0 135 1 (by decide +kernel)

theorem g0_136 : Slice (root cfg vals data 0) 136 137 :=
  geometry cfg vals data 0 136 1 (by decide +kernel)

theorem g0_137 : Slice (root cfg vals data 0) 137 138 :=
  geometry cfg vals data 0 137 1 (by decide +kernel)

theorem g0_138 : Slice (root cfg vals data 0) 138 139 :=
  geometry cfg vals data 0 138 1 (by decide +kernel)

end E612.Odd.Weave.T9
