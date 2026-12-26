import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g6_57 : Slice (root cfg vals data 6) 57 58 :=
  geometry cfg vals data 6 57 1 (by decide +kernel)

theorem g6_58 : Slice (root cfg vals data 6) 58 59 :=
  geometry cfg vals data 6 58 1 (by decide +kernel)

theorem g6_59 : Slice (root cfg vals data 6) 59 60 :=
  geometry cfg vals data 6 59 1 (by decide +kernel)

theorem g6_60 : Slice (root cfg vals data 6) 60 64 :=
  geometry cfg vals data 6 60 4 (by decide +kernel)

theorem g6_64 : Slice (root cfg vals data 6) 64 81 :=
  geometry cfg vals data 6 64 17 (by decide +kernel)

theorem g6_81 : Slice (root cfg vals data 6) 81 102 :=
  geometry cfg vals data 6 81 21 (by decide +kernel)

theorem g6_102 : Slice (root cfg vals data 6) 102 139 :=
  geometry cfg vals data 6 102 37 (by decide +kernel)

theorem g6_139 : Slice (root cfg vals data 6) 139 153 :=
  geometry cfg vals data 6 139 14 (by decide +kernel)

theorem g6_153 : Slice (root cfg vals data 6) 153 160 :=
  geometry cfg vals data 6 153 7 (by decide +kernel)

theorem g7_0 : Slice (root cfg vals data 7) 0 38 :=
  geometry cfg vals data 7 0 38 (by decide +kernel)

theorem g7_38 : Slice (root cfg vals data 7) 38 40 :=
  geometry cfg vals data 7 38 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
