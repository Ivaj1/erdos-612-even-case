import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g3_110 : Slice (root cfg vals data 3) 110 112 :=
  geometry cfg vals data 3 110 2 (by decide +kernel)

theorem g3_112 : Slice (root cfg vals data 3) 112 115 :=
  geometry cfg vals data 3 112 3 (by decide +kernel)

theorem g3_115 : Slice (root cfg vals data 3) 115 124 :=
  geometry cfg vals data 3 115 9 (by decide +kernel)

theorem g3_124 : Slice (root cfg vals data 3) 124 129 :=
  geometry cfg vals data 3 124 5 (by decide +kernel)

theorem g3_129 : Slice (root cfg vals data 3) 129 133 :=
  geometry cfg vals data 3 129 4 (by decide +kernel)

theorem g3_133 : Slice (root cfg vals data 3) 133 136 :=
  geometry cfg vals data 3 133 3 (by decide +kernel)

theorem g3_136 : Slice (root cfg vals data 3) 136 139 :=
  geometry cfg vals data 3 136 3 (by decide +kernel)

theorem g3_139 : Slice (root cfg vals data 3) 139 145 :=
  geometry cfg vals data 3 139 6 (by decide +kernel)

theorem g3_145 : Slice (root cfg vals data 3) 145 159 :=
  geometry cfg vals data 3 145 14 (by decide +kernel)

theorem g3_159 : Slice (root cfg vals data 3) 159 169 :=
  geometry cfg vals data 3 159 10 (by decide +kernel)

end E612.Odd.Weave.T9
