import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g0_105 : Slice (root cfg vals data 0) 105 106 :=
  geometry cfg vals data 0 105 1 (by decide +kernel)

theorem g0_106 : Slice (root cfg vals data 0) 106 107 :=
  geometry cfg vals data 0 106 1 (by decide +kernel)

theorem g0_107 : Slice (root cfg vals data 0) 107 109 :=
  geometry cfg vals data 0 107 2 (by decide +kernel)

theorem g0_109 : Slice (root cfg vals data 0) 109 112 :=
  geometry cfg vals data 0 109 3 (by decide +kernel)

theorem g0_112 : Slice (root cfg vals data 0) 112 114 :=
  geometry cfg vals data 0 112 2 (by decide +kernel)

theorem g0_114 : Slice (root cfg vals data 0) 114 116 :=
  geometry cfg vals data 0 114 2 (by decide +kernel)

theorem g0_116 : Slice (root cfg vals data 0) 116 118 :=
  geometry cfg vals data 0 116 2 (by decide +kernel)

theorem g0_118 : Slice (root cfg vals data 0) 118 120 :=
  geometry cfg vals data 0 118 2 (by decide +kernel)

theorem g0_120 : Slice (root cfg vals data 0) 120 122 :=
  geometry cfg vals data 0 120 2 (by decide +kernel)

theorem g0_122 : Slice (root cfg vals data 0) 122 124 :=
  geometry cfg vals data 0 122 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
