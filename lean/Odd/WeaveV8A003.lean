import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g0_124 : Slice (root cfg vals data 0) 124 126 :=
  geometry cfg vals data 0 124 2 (by decide +kernel)

theorem g0_126 : Slice (root cfg vals data 0) 126 128 :=
  geometry cfg vals data 0 126 2 (by decide +kernel)

theorem g0_128 : Slice (root cfg vals data 0) 128 130 :=
  geometry cfg vals data 0 128 2 (by decide +kernel)

theorem g0_130 : Slice (root cfg vals data 0) 130 132 :=
  geometry cfg vals data 0 130 2 (by decide +kernel)

theorem g0_132 : Slice (root cfg vals data 0) 132 134 :=
  geometry cfg vals data 0 132 2 (by decide +kernel)

theorem g0_134 : Slice (root cfg vals data 0) 134 136 :=
  geometry cfg vals data 0 134 2 (by decide +kernel)

theorem g0_136 : Slice (root cfg vals data 0) 136 138 :=
  geometry cfg vals data 0 136 2 (by decide +kernel)

theorem g0_138 : Slice (root cfg vals data 0) 138 140 :=
  geometry cfg vals data 0 138 2 (by decide +kernel)

theorem g0_140 : Slice (root cfg vals data 0) 140 142 :=
  geometry cfg vals data 0 140 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
