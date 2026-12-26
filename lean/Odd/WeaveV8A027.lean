import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g9_44 : Slice (root cfg vals data 9) 44 61 :=
  geometry cfg vals data 9 44 17 (by decide +kernel)

theorem g9_61 : Slice (root cfg vals data 9) 61 85 :=
  geometry cfg vals data 9 61 24 (by decide +kernel)

theorem g9_85 : Slice (root cfg vals data 9) 85 151 :=
  geometry cfg vals data 9 85 66 (by decide +kernel)

theorem g10_0 : Slice (root cfg vals data 10) 0 25 :=
  geometry cfg vals data 10 0 25 (by decide +kernel)

theorem g10_25 : Slice (root cfg vals data 10) 25 27 :=
  geometry cfg vals data 10 25 2 (by decide +kernel)

theorem g10_27 : Slice (root cfg vals data 10) 27 28 :=
  geometry cfg vals data 10 27 1 (by decide +kernel)

theorem g10_28 : Slice (root cfg vals data 10) 28 29 :=
  geometry cfg vals data 10 28 1 (by decide +kernel)

theorem g10_29 : Slice (root cfg vals data 10) 29 30 :=
  geometry cfg vals data 10 29 1 (by decide +kernel)

theorem g10_30 : Slice (root cfg vals data 10) 30 31 :=
  geometry cfg vals data 10 30 1 (by decide +kernel)

theorem g10_31 : Slice (root cfg vals data 10) 31 32 :=
  geometry cfg vals data 10 31 1 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
