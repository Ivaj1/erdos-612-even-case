import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g1_135 : Slice (root cfg vals data 1) 135 136 :=
  geometry cfg vals data 1 135 1 (by decide +kernel)

theorem g1_136 : Slice (root cfg vals data 1) 136 137 :=
  geometry cfg vals data 1 136 1 (by decide +kernel)

theorem g1_137 : Slice (root cfg vals data 1) 137 138 :=
  geometry cfg vals data 1 137 1 (by decide +kernel)

theorem g1_138 : Slice (root cfg vals data 1) 138 139 :=
  geometry cfg vals data 1 138 1 (by decide +kernel)

theorem g1_139 : Slice (root cfg vals data 1) 139 140 :=
  geometry cfg vals data 1 139 1 (by decide +kernel)

theorem g1_140 : Slice (root cfg vals data 1) 140 141 :=
  geometry cfg vals data 1 140 1 (by decide +kernel)

theorem g1_141 : Slice (root cfg vals data 1) 141 142 :=
  geometry cfg vals data 1 141 1 (by decide +kernel)

theorem g1_142 : Slice (root cfg vals data 1) 142 143 :=
  geometry cfg vals data 1 142 1 (by decide +kernel)

theorem g1_143 : Slice (root cfg vals data 1) 143 144 :=
  geometry cfg vals data 1 143 1 (by decide +kernel)

end E612.Odd.Weave.T9
