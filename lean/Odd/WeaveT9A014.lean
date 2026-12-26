import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g2_126 : Slice (root cfg vals data 2) 126 127 :=
  geometry cfg vals data 2 126 1 (by decide +kernel)

theorem g2_127 : Slice (root cfg vals data 2) 127 128 :=
  geometry cfg vals data 2 127 1 (by decide +kernel)

theorem g2_128 : Slice (root cfg vals data 2) 128 129 :=
  geometry cfg vals data 2 128 1 (by decide +kernel)

theorem g2_129 : Slice (root cfg vals data 2) 129 130 :=
  geometry cfg vals data 2 129 1 (by decide +kernel)

theorem g2_130 : Slice (root cfg vals data 2) 130 132 :=
  geometry cfg vals data 2 130 2 (by decide +kernel)

theorem g2_132 : Slice (root cfg vals data 2) 132 135 :=
  geometry cfg vals data 2 132 3 (by decide +kernel)

theorem g2_135 : Slice (root cfg vals data 2) 135 139 :=
  geometry cfg vals data 2 135 4 (by decide +kernel)

theorem g2_139 : Slice (root cfg vals data 2) 139 141 :=
  geometry cfg vals data 2 139 2 (by decide +kernel)

theorem g2_141 : Slice (root cfg vals data 2) 141 144 :=
  geometry cfg vals data 2 141 3 (by decide +kernel)

theorem g2_144 : Slice (root cfg vals data 2) 144 156 :=
  geometry cfg vals data 2 144 12 (by decide +kernel)

theorem g2_156 : Slice (root cfg vals data 2) 156 171 :=
  geometry cfg vals data 2 156 15 (by decide +kernel)

theorem g2_171 : Slice (root cfg vals data 2) 171 172 :=
  geometry cfg vals data 2 171 1 (by decide +kernel)

end E612.Odd.Weave.T9
