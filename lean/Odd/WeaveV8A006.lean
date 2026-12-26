import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g1_0 : Slice (root cfg vals data 1) 0 75 :=
  geometry cfg vals data 1 0 75 (by decide +kernel)

theorem g1_75 : Slice (root cfg vals data 1) 75 80 :=
  geometry cfg vals data 1 75 5 (by decide +kernel)

theorem g1_80 : Slice (root cfg vals data 1) 80 83 :=
  geometry cfg vals data 1 80 3 (by decide +kernel)

theorem g1_83 : Slice (root cfg vals data 1) 83 84 :=
  geometry cfg vals data 1 83 1 (by decide +kernel)

theorem g1_84 : Slice (root cfg vals data 1) 84 85 :=
  geometry cfg vals data 1 84 1 (by decide +kernel)

theorem g1_85 : Slice (root cfg vals data 1) 85 86 :=
  geometry cfg vals data 1 85 1 (by decide +kernel)

theorem g1_86 : Slice (root cfg vals data 1) 86 87 :=
  geometry cfg vals data 1 86 1 (by decide +kernel)

theorem g1_87 : Slice (root cfg vals data 1) 87 88 :=
  geometry cfg vals data 1 87 1 (by decide +kernel)

theorem g1_88 : Slice (root cfg vals data 1) 88 89 :=
  geometry cfg vals data 1 88 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
