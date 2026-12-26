import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g13_18 : Slice (root cfg vals data 13) 18 19 :=
  geometry cfg vals data 13 18 1 (by decide +kernel)

theorem g13_19 : Slice (root cfg vals data 13) 19 20 :=
  geometry cfg vals data 13 19 1 (by decide +kernel)

theorem g13_20 : Slice (root cfg vals data 13) 20 23 :=
  geometry cfg vals data 13 20 3 (by decide +kernel)

theorem g13_23 : Slice (root cfg vals data 13) 23 37 :=
  geometry cfg vals data 13 23 14 (by decide +kernel)

theorem g13_37 : Slice (root cfg vals data 13) 37 121 :=
  geometry cfg vals data 13 37 84 (by decide +kernel)

theorem g13_121 : Slice (root cfg vals data 13) 121 139 :=
  geometry cfg vals data 13 121 18 (by decide +kernel)

theorem g14_0 : Slice (root cfg vals data 14) 0 9 :=
  geometry cfg vals data 14 0 9 (by decide +kernel)

theorem g14_9 : Slice (root cfg vals data 14) 9 11 :=
  geometry cfg vals data 14 9 2 (by decide +kernel)

theorem g14_11 : Slice (root cfg vals data 14) 11 12 :=
  geometry cfg vals data 14 11 1 (by decide +kernel)

theorem g14_12 : Slice (root cfg vals data 14) 12 13 :=
  geometry cfg vals data 14 12 1 (by decide +kernel)

theorem g14_13 : Slice (root cfg vals data 14) 13 14 :=
  geometry cfg vals data 14 13 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
