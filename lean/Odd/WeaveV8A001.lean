import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g0_96 : Slice (root cfg vals data 0) 96 97 :=
  geometry cfg vals data 0 96 1 (by decide +kernel)

theorem g0_97 : Slice (root cfg vals data 0) 97 98 :=
  geometry cfg vals data 0 97 1 (by decide +kernel)

theorem g0_98 : Slice (root cfg vals data 0) 98 99 :=
  geometry cfg vals data 0 98 1 (by decide +kernel)

theorem g0_99 : Slice (root cfg vals data 0) 99 100 :=
  geometry cfg vals data 0 99 1 (by decide +kernel)

theorem g0_100 : Slice (root cfg vals data 0) 100 101 :=
  geometry cfg vals data 0 100 1 (by decide +kernel)

theorem g0_101 : Slice (root cfg vals data 0) 101 102 :=
  geometry cfg vals data 0 101 1 (by decide +kernel)

theorem g0_102 : Slice (root cfg vals data 0) 102 103 :=
  geometry cfg vals data 0 102 1 (by decide +kernel)

theorem g0_103 : Slice (root cfg vals data 0) 103 104 :=
  geometry cfg vals data 0 103 1 (by decide +kernel)

theorem g0_104 : Slice (root cfg vals data 0) 104 105 :=
  geometry cfg vals data 0 104 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
